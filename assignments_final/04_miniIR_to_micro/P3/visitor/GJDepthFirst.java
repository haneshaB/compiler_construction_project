package visitor;

import syntaxtree.*;
import java.util.*;

public class GJDepthFirst<R,A> implements GJVisitor<R,A> {
   private final StringBuilder output = new StringBuilder();
   private int nextTemp = 0;

   public GJDepthFirst() {}

   public String getOutput() {
      return output.toString();
   }

   private void line(String text) {
      output.append(text).append('\n');
   }

   private String freshTemp() {
      return "TEMP " + (nextTemp++);
   }

   private static String temp(Temp n) {
      return "TEMP " + n.f1.f0.tokenImage;
   }

   private static String integer(IntegerLiteral n) {
      return n.f0.tokenImage;
   }

   private static String label(Label n) {
      return n.f0.tokenImage;
   }

   private static String operator(Operator n) {
      return ((NodeToken) n.f0.choice).tokenImage;
   }

   private static String simple(Exp e) {
      Node c = e.f0.choice;
      if (c instanceof Temp) return temp((Temp) c);
      if (c instanceof IntegerLiteral) return integer((IntegerLiteral) c);
      if (c instanceof Label) return label((Label) c);
      return null;
   }

   private static boolean isTemp(String s) {
      return s.startsWith("TEMP ");
   }

   private static int maxTemp(Node n) {
      final int[] max = {-1};
      n.accept(new visitor.DepthFirstVisitor() {
         @Override public void visit(Temp t) {
            int v = Integer.parseInt(t.f1.f0.tokenImage);
            if (v > max[0]) max[0] = v;
         }
      });
      return max[0];
   }

   private final IdentityHashMap<Exp, Boolean> stmtExpCache =
      new IdentityHashMap<Exp, Boolean>();

   private boolean hasStmtExp(Exp e) {
      Boolean cached = stmtExpCache.get(e);
      if (cached != null) return cached.booleanValue();

      final boolean[] found = {false};
      e.accept(new visitor.DepthFirstVisitor() {
         @Override public void visit(StmtExp s) {
            found[0] = true;
         }
      });
      stmtExpCache.put(e, Boolean.valueOf(found[0]));
      return found[0];
   }

   private List<String> operands(List<Exp> es, boolean[] needTemp) {
      int n = es.size();
      boolean[] laterEffects = new boolean[n];
      boolean seen = false;

      for (int i = n - 1; i >= 0; i--) {
         laterEffects[i] = seen;
         if (hasStmtExp(es.get(i))) seen = true;
      }

      List<String> out = new ArrayList<String>();
      for (int i = 0; i < n; i++) {
         Exp e = es.get(i);
         String s = simple(e);

         if (s == null) {
            String t = freshTemp();
            emitExpTo(e, t);
            out.add(t);
         } else if (isTemp(s)) {
            if (laterEffects[i]) {
               String t = freshTemp();
               line("MOVE " + t + " " + s);
               out.add(t);
            } else {
               out.add(s);
            }
         } else {
            if (needTemp[i]) {
               String t = freshTemp();
               line("MOVE " + t + " " + s);
               out.add(t);
            } else {
               out.add(s);
            }
         }
      }
      return out;
   }

   private String one(Exp e, boolean needTemp) {
      return operands(
         Arrays.asList(e), new boolean[]{needTemp}
      ).get(0);
   }

   private List<Exp> callArgs(Call c) {
      List<Exp> args = new ArrayList<Exp>();
      for (Enumeration<Node> it = c.f3.elements();
           it.hasMoreElements();) {
         args.add((Exp) it.nextElement());
      }
      return args;
   }

   private void emitExpTo(Exp e, String target) {
      Node c = e.f0.choice;
      String s = simple(e);

      if (s != null) {
         line("MOVE " + target + " " + s);
         return;
      }

      if (c instanceof StmtExp) {
         StmtExp se = (StmtExp) c;
         se.f1.accept(this, null);
         emitExpTo(se.f3, target);
         return;
      }

      if (c instanceof HAllocate) {
         HAllocate h = (HAllocate) c;
         String size = one(h.f1, false);
         line("MOVE " + target + " HALLOCATE " + size);
         return;
      }

      if (c instanceof BinOp) {
         BinOp b = (BinOp) c;
         List<String> v = operands(
            Arrays.asList(b.f1, b.f2),
            new boolean[]{true, false}
         );
         line("MOVE " + target + " " + operator(b.f0)
            + " " + v.get(0) + " " + v.get(1));
         return;
      }

      if (c instanceof Call) {
         Call call = (Call) c;
         List<Exp> all = new ArrayList<Exp>();
         all.add(call.f1);
         all.addAll(callArgs(call));

         boolean[] need = new boolean[all.size()];
         Arrays.fill(need, true);
         need[0] = false;

         List<String> v = operands(all, need);
         StringBuilder sb = new StringBuilder();
         sb.append("MOVE ").append(target).append(" CALL ")
            .append(v.get(0)).append(" (");

         for (int i = 1; i < v.size(); i++) {
            sb.append(' ').append(v.get(i));
         }
         sb.append(" )");
         line(sb.toString());
         return;
      }

      throw new IllegalStateException(
         "unexpected expression: " + c.getClass().getName()
      );
   }

   public R visit(NodeList n, A argu) {
      for (Enumeration<Node> e = n.elements(); e.hasMoreElements();)
         e.nextElement().accept(this, argu);
      return null;
   }

   public R visit(NodeListOptional n, A argu) {
      for (Enumeration<Node> e = n.elements(); e.hasMoreElements();)
         e.nextElement().accept(this, argu);
      return null;
   }

   public R visit(NodeOptional n, A argu) {
      return n.present() ? n.node.accept(this, argu) : null;
   }

   public R visit(NodeSequence n, A argu) {
      for (Enumeration<Node> e = n.elements(); e.hasMoreElements();)
         e.nextElement().accept(this, argu);
      return null;
   }

   public R visit(NodeToken n, A argu) {
      return null;
   }

   public R visit(Goal n, A argu) {
      nextTemp = maxTemp(n.f1) + 1;
      line("MAIN");
      n.f1.accept(this, argu);
      line("END");
      n.f3.accept(this, argu);
      return null;
   }

   public R visit(StmtList n, A argu) {
      for (Enumeration<Node> e = n.f0.elements(); e.hasMoreElements();) {
         NodeSequence seq = (NodeSequence) e.nextElement();
         NodeOptional lab = (NodeOptional) seq.elementAt(0);
         if (lab.present()) line(label((Label) lab.node));
         seq.elementAt(1).accept(this, argu);
      }
      return null;
   }

   public R visit(Procedure n, A argu) {
      int params = Integer.parseInt(integer(n.f2));
      nextTemp = Math.max(maxTemp(n.f4), params - 1) + 1;
      line(label(n.f0) + " [" + integer(n.f2) + "]");
      line("BEGIN");
      StmtExp se = n.f4;
      se.f1.accept(this, argu);
      line("RETURN " + one(se.f3, false));
      line("END");
      return null;
   }

   public R visit(Stmt n, A argu) {
      n.f0.accept(this, argu);
      return null;
   }

   public R visit(NoOpStmt n, A argu) {
      line("NOOP");
      return null;
   }

   public R visit(ErrorStmt n, A argu) {
      line("ERROR");
      return null;
   }

   public R visit(CJumpStmt n, A argu) {
      String cond = one(n.f1, true);
      line("CJUMP " + cond + " " + label(n.f2));
      return null;
   }

   public R visit(JumpStmt n, A argu) {
      line("JUMP " + label(n.f1));
      return null;
   }

   public R visit(HStoreStmt n, A argu) {
      List<String> v = operands(
         Arrays.asList(n.f1, n.f3),
         new boolean[]{true, true}
      );
      line("HSTORE " + v.get(0) + " "
         + integer(n.f2) + " " + v.get(1));
      return null;
   }

   public R visit(HLoadStmt n, A argu) {
      String base = one(n.f2, true);
      line("HLOAD " + temp(n.f1) + " "
         + base + " " + integer(n.f3));
      return null;
   }

   public R visit(MoveStmt n, A argu) {
      emitExpTo(n.f2, temp(n.f1));
      return null;
   }

   public R visit(PrintStmt n, A argu) {
      line("PRINT " + one(n.f1, false));
      return null;
   }

   public R visit(Exp n, A argu) {
      throw new UnsupportedOperationException(
         "Exp must be lowered by its enclosing instruction"
      );
   }

   public R visit(StmtExp n, A argu) {
      throw new UnsupportedOperationException(
         "StmtExp must be inlined by its enclosing expression"
      );
   }

   public R visit(Call n, A argu) {
      throw new UnsupportedOperationException(
         "Call must be lowered by its enclosing expression"
      );
   }

   public R visit(HAllocate n, A argu) {
      throw new UnsupportedOperationException(
         "HAllocate must be lowered by its enclosing expression"
      );
   }

   public R visit(BinOp n, A argu) {
      throw new UnsupportedOperationException(
         "BinOp must be lowered by its enclosing expression"
      );
   }

   public R visit(Operator n, A argu) {
      return null;
   }

   public R visit(Temp n, A argu) {
      return null;
   }

   public R visit(IntegerLiteral n, A argu) {
      return null;
   }

   public R visit(Label n, A argu) {
      return null;
   }
}