package visitor;

import syntaxtree.*;
import java.util.*;

/**
 * Pass 1: collect classes, inheritance and declared fields.
 * Pass 2: collect methods, parameters and locals.
 * Pass 3: compute inherited field offsets and virtual-method slots.
 * Pass 4: emit miniIR.
 **/
public class GJDepthFirst<R,A> implements GJVisitor<R,A> {

    private final int pass;
    private static final Model model = new Model();

    private ClassInfo currentClass;
    private MethodInfo currentMethod;
    private int nextTemp;
    private int labelCounter;

    public GJDepthFirst() {
        this(4);
    }

    public GJDepthFirst(int p) {
        this.pass = p;
        this.labelCounter = 0;
    }

    public static void resetModel() {
        model.reset();
    }

    public static void prepareLayouts() {
        model.buildLayouts();
    }

    public static String generatedOutput() {
        return model.output.toString();
    }

    /* -------------------- shared compiler model -------------------- */

    static final class Model {
        final LinkedHashMap<String,ClassInfo> classes =
            new LinkedHashMap<String,ClassInfo>();
        final StringBuilder output = new StringBuilder();

        void reset() {
            classes.clear();
            output.setLength(0);
        }

        ClassInfo getClass(String name) {
            return classes.get(name);
        }

        void buildLayouts() {
            for (ClassInfo c : classes.values()) {
                buildClass(c, new HashSet<String>());
            }
        }

        private void buildClass(ClassInfo c, Set<String> visiting) {
            if (c.layoutReady) return;
            if (visiting.contains(c.name))
                throw new RuntimeException("Cyclic inheritance involving " + c.name);
            visiting.add(c.name);

            ClassInfo p = c.parent == null ? null : classes.get(c.parent);
            if (p != null) buildClass(p, visiting);

            c.allFields.clear();
            c.fieldMap.clear();

            if (p != null) {
                for (FieldInfo f : p.allFields) {
                    FieldInfo copy = f.copy();
                    c.allFields.add(copy);
                    c.fieldMap.put(copy.name, copy);
                }
            }

            for (FieldInfo f : c.declaredFields) {
                FieldInfo actual = f.copy();
                actual.offset = 4 * (c.allFields.size() + 1);
                c.allFields.add(actual);
                c.fieldMap.put(actual.name, actual);
            }

            c.methodOrder.clear();
            c.methodSlots.clear();
            if (p != null) {
                for (MethodInfo pm : p.methodOrder) {
                    c.methodOrder.add(pm);
                    c.methodSlots.put(pm.name, c.methodOrder.size() - 1);
                }
            }

            for (MethodInfo m : c.declaredMethods.values()) {
                Integer slot = c.methodSlots.get(m.name);
                if (slot != null) {
                    c.methodOrder.set(slot, m);
                } else {
                    c.methodSlots.put(m.name, c.methodOrder.size());
                    c.methodOrder.add(m);
                }
            }

            for (int i = 0; i < c.methodOrder.size(); i++) {
                c.methodOrder.get(i).slot = i;
            }

            for (MethodInfo m : c.declaredMethods.values()) {
                int t = 1; // TEMP 0 is this
                for (String pName : m.parameters.keySet()) {
                    m.paramTemps.put(pName, t++);
                }
                for (String lName : m.locals.keySet()) {
                    m.localTemps.put(lName, t++);
                }
            }

            c.layoutReady = true;
            visiting.remove(c.name);
        }

        MethodInfo lookupMethod(String className, String methodName) {
            ClassInfo c = classes.get(className);
            while (c != null) {
                MethodInfo m = c.declaredMethods.get(methodName);
                if (m != null) return m;
                c = c.parent == null ? null : classes.get(c.parent);
            }
            return null;
        }

        FieldInfo lookupField(String className, String fieldName) {
            ClassInfo c = classes.get(className);
            while (c != null) {
                FieldInfo f = c.fieldMap.get(fieldName);
                if (f != null) return f;
                c = c.parent == null ? null : classes.get(c.parent);
            }
            return null;
        }
    }

    static final class ClassInfo {
        final String name;
        String parent;
        final List<FieldInfo> declaredFields = new ArrayList<FieldInfo>();
        final LinkedHashMap<String,MethodInfo> declaredMethods =
            new LinkedHashMap<String,MethodInfo>();

        final List<FieldInfo> allFields = new ArrayList<FieldInfo>();
        final LinkedHashMap<String,FieldInfo> fieldMap =
            new LinkedHashMap<String,FieldInfo>();
        final List<MethodInfo> methodOrder = new ArrayList<MethodInfo>();
        final LinkedHashMap<String,Integer> methodSlots =
            new LinkedHashMap<String,Integer>();
        boolean layoutReady = false;

        ClassInfo(String n) { name = n; }
    }

    static final class FieldInfo {
        final String name;
        final String type;
        int offset;
        String owner;

        FieldInfo(String n, String t, String o) {
            name = n; type = t; owner = o;
        }

        FieldInfo copy() {
            FieldInfo x = new FieldInfo(name, type, owner);
            x.offset = offset;
            return x;
        }
    }

    static final class MethodInfo {
        final String name;
        final String owner;
        String returnType;
        final LinkedHashMap<String,String> parameters =
            new LinkedHashMap<String,String>();
        final LinkedHashMap<String,String> locals =
            new LinkedHashMap<String,String>();
        final LinkedHashMap<String,Integer> paramTemps =
            new LinkedHashMap<String,Integer>();
        final LinkedHashMap<String,Integer> localTemps =
            new LinkedHashMap<String,Integer>();
        int slot = -1;

        MethodInfo(String n, String o) {
            name = n; owner = o;
        }
    }

    static final class Expr {
        final String text;
        final String type;
        final String prelude;
        Expr(String t, String ty) { this(t, ty, ""); }
        Expr(String t, String ty, String p) {
            text = t; type = ty; prelude = p;
        }
    }

    static final class Binding {
        final boolean field;
        final String type;
        final int temp;
        final int offset;

        Binding(boolean f, String t, int tmp, int off) {
            field = f; type = t; temp = tmp; offset = off;
        }
    }

    /* -------------------- helpers -------------------- */

    private String label() {
        return "L" + (labelCounter++);
    }

    private int temp() {
        return nextTemp++;
    }

    private void emit(String s) {
        model.output.append(s);
    }

    private String idText(Identifier n) {
        return n.f0.tokenImage;
    }

    private String typeOf(Type n, A a) {
        Object x = n.accept(this, a);
        return x == null ? "unknown" : x.toString();
    }

    private Binding resolve(String name) {
        if (currentMethod != null) {
            Integer t = currentMethod.paramTemps.get(name);
            if (t != null)
                return new Binding(false, currentMethod.parameters.get(name), t, -1);

            t = currentMethod.localTemps.get(name);
            if (t != null)
                return new Binding(false, currentMethod.locals.get(name), t, -1);
        }

        if (currentClass != null) {
            FieldInfo f = model.lookupField(currentClass.name, name);
            if (f != null)
                return new Binding(true, f.type, -1, f.offset);
        }
        return null;
    }

    private Expr makeBinary(String op, Expr left, Expr right, String type) {
        int out = temp();
        String p = left.prelude + right.prelude +
                   "MOVE TEMP " + out + " " + op + " " +
                   left.text + " " + right.text + "\n";
        return new Expr("TEMP " + out, type, p);
    }

    private Expr fieldRead(FieldInfo f) {
        int t = temp();
        return new Expr("TEMP " + t, f.type,
            "HLOAD TEMP " + t + " TEMP 0 " + f.offset + "\n");
    }

    private Expr arrayRead(Expr array, Expr index) {
        int a = temp(), i = temp(), scaled = temp(), addr = temp(), value = temp();
        String p = array.prelude +
            "MOVE TEMP " + a + " " + array.text + "\n" +
            index.prelude +
            "MOVE TEMP " + i + " " + index.text + "\n" +
            "MOVE TEMP " + scaled + " TIMES TEMP " + i + " 4\n" +
            "MOVE TEMP " + addr + " PLUS TEMP " + a + " TEMP " + scaled + "\n" +
            "HLOAD TEMP " + value + " TEMP " + addr + " 4\n";
        return new Expr("TEMP " + value, "int", p);
    }

    private Expr arrayLength(Expr array) {
        int a = temp(), l = temp();
        String p = array.prelude +
            "MOVE TEMP " + a + " " + array.text + "\n" +
            "HLOAD TEMP " + l + " TEMP " + a + " 0\n";
        return new Expr("TEMP " + l, "int", p);
    }

    private Expr newArray(Expr size) {
        int n=temp(), bytes=temp(), a=temp(), i=temp(), last=temp(), scaled=temp(), addr=temp();
        String start=label(), end=label();
        String p = size.prelude +
            "MOVE TEMP " + n + " " + size.text + "\n" +
            "MOVE TEMP " + bytes + " PLUS TEMP " + n + " 1\n" +
            "MOVE TEMP " + bytes + " TIMES TEMP " + bytes + " 4\n" +
            "MOVE TEMP " + a + " HALLOCATE TEMP " + bytes + "\n" +
            "HSTORE TEMP " + a + " 0 TEMP " + n + "\n" +
            "MOVE TEMP " + i + " 0\n" +
            "MOVE TEMP " + last + " MINUS TEMP " + n + " 1\n" +
            start + "\n" +
            "CJUMP LE TEMP " + i + " TEMP " + last + " " + end + "\n" +
            "MOVE TEMP " + scaled + " TIMES TEMP " + i + " 4\n" +
            "MOVE TEMP " + addr + " PLUS TEMP " + a + " TEMP " + scaled + "\n" +
            "HSTORE TEMP " + addr + " 4 0\n" +
            "MOVE TEMP " + i + " PLUS TEMP " + i + " 1\n" +
            "JUMP " + start + "\n" +
            end + "\nNOOP\n";
        return new Expr("TEMP " + a, "int[]", p);
    }

    private Expr newObject(String className) {
        ClassInfo c = model.getClass(className);
        if (c == null) return new Expr("0", className);

        int obj = temp(), vt = temp();
        int size = 4 * (c.allFields.size() + 1);
        int vsize = 4 * c.methodOrder.size();

        StringBuilder p = new StringBuilder();
        p.append("MOVE TEMP ").append(obj).append(" HALLOCATE ").append(size).append("\n");
        p.append("MOVE TEMP ").append(vt).append(" HALLOCATE ").append(vsize).append("\n");
        for (int i = 0; i < c.methodOrder.size(); i++) {
            MethodInfo m = c.methodOrder.get(i);
            p.append("HSTORE TEMP ").append(vt).append(" ").append(i * 4)
             .append(" ").append(m.owner).append("_").append(m.name).append("\n");
        }
        p.append("HSTORE TEMP ").append(obj).append(" 0 TEMP ").append(vt).append("\n");
        for (FieldInfo f : c.allFields) {
            p.append("HSTORE TEMP ").append(obj).append(" ").append(f.offset).append(" 0\n");
        }
        return new Expr("TEMP " + obj, className, p.toString());
    }

    private Expr messageSend(Expr receiver, String methodName, List<Expr> args) {
        MethodInfo m = model.lookupMethod(receiver.type, methodName);
        if (m == null) return new Expr("0", "int");

        int recv = temp(), vt = temp(), fn = temp(), out = temp();
        StringBuilder p = new StringBuilder();
        p.append(receiver.prelude);
        p.append("MOVE TEMP ").append(recv).append(" ").append(receiver.text).append("\n");
        p.append("HLOAD TEMP ").append(vt).append(" TEMP ").append(recv).append(" 0\n");
        p.append("HLOAD TEMP ").append(fn).append(" TEMP ").append(vt)
         .append(" ").append(m.slot * 4).append("\n");

        List<Integer> argTemps = new ArrayList<Integer>();
        for (Expr e : args) {
            p.append(e.prelude);
            int at = temp();
            argTemps.add(at);
            p.append("MOVE TEMP ").append(at).append(" ").append(e.text).append("\n");
        }

        p.append("MOVE TEMP ").append(out).append(" CALL TEMP ").append(fn)
         .append(" (TEMP ").append(recv);
        for (Integer at : argTemps) p.append(" TEMP ").append(at);
        p.append(")\n");

        return new Expr("TEMP " + out, m.returnType, p.toString());
    }

    private Expr makeAnd(Expr left, Expr right) {
        int l = temp(), r = temp(), out = temp();
        String falseLabel = label();
        String done = label();
        String p = left.prelude +
            "MOVE TEMP " + l + " " + left.text + "\n" +
            "CJUMP TEMP " + l + " " + falseLabel + "\n" +
            right.prelude +
            "MOVE TEMP " + r + " " + right.text + "\n" +
            "MOVE TEMP " + out + " TEMP " + r + "\n" +
            "JUMP " + done + "\n" +
            falseLabel + "\n" +
            "MOVE TEMP " + out + " 0\n" +
            done + "\n" +
            "NOOP\n";
        return new Expr("TEMP " + out, "boolean", p);
    }

    private Expr makeOr(Expr left, Expr right) {
        int l = temp(), r = temp(), out = temp();
        String falseLabel = label();
        String done = label();
        String p = left.prelude +
            "MOVE TEMP " + l + " " + left.text + "\n" +
            "CJUMP TEMP " + l + " " + falseLabel + "\n" +
            "MOVE TEMP " + out + " 1\n" +
            "JUMP " + done + "\n" +
            falseLabel + "\n" +
            right.prelude +
            "MOVE TEMP " + r + " " + right.text + "\n" +
            "MOVE TEMP " + out + " TEMP " + r + "\n" +
            done + "\n" +
            "NOOP\n";
        return new Expr("TEMP " + out, "boolean", p);
    }

    private void appendStatements(String code) {
        if (code != null && code.length() != 0) {
            emit(code);
            if (!code.endsWith("\n")) emit("\n");
        }
    }

    /* -------------------- generic nodes -------------------- */

    public R visit(NodeList n, A a) {
        StringBuilder s = new StringBuilder();
        for (Enumeration<Node> e=n.elements(); e.hasMoreElements();) {
            Object x=e.nextElement().accept(this,a);
            if (x != null) s.append(x.toString());
        }
        return (R)s.toString();
    }

    public R visit(NodeListOptional n, A a) {
        if (!n.present()) return (R)"";
        StringBuilder s = new StringBuilder();
        for (Enumeration<Node> e=n.elements(); e.hasMoreElements();) {
            Object x=e.nextElement().accept(this,a);
            if (x != null) s.append(x.toString());
        }
        return (R)s.toString();
    }

    public R visit(NodeOptional n, A a) {
        return n.present() ? n.node.accept(this,a) : (R)"";
    }

    public R visit(NodeSequence n, A a) {
        StringBuilder s = new StringBuilder();
        for (Enumeration<Node> e=n.elements(); e.hasMoreElements();) {
            Object x=e.nextElement().accept(this,a);
            if (x != null) s.append(x.toString());
        }
        return (R)s.toString();
    }

    public R visit(NodeToken n, A a) {
        return (R)n.tokenImage;
    }

    /* -------------------- Pass 1/2/3/4 root -------------------- */

    public R visit(Goal n, A a) {
        if (pass == 1) {
            n.f0.accept(this,a);
            n.f1.accept(this,a);
            return (R)"";
        }

        if (pass == 2) {
            n.f0.accept(this,a);
            n.f1.accept(this,a);
            return (R)"";
        }

        if (pass == 3) {
            model.buildLayouts();
            return (R)"";
        }

        n.f0.accept(this,a);       // emits MAIN
        emit("END\n");
        n.f1.accept(this,a);       // emits procedures
        return (R)"";
    }

    public R visit(MainClass n, A a) {
        if (pass == 4) {
            emit("MAIN\n");
            Object x = n.f14.accept(this,a);
            if (x != null) emit(x.toString());
            return (R)"";
        }
        return (R)"";
    }

    public R visit(TypeDeclaration n, A a) {
        return n.f0.accept(this,a);
    }

    /* -------------------- Pass 1: classes and fields -------------------- */

    public R visit(ClassDeclaration n, A a) {
        String name=idText((Identifier)n.f1);

        if (pass == 1) {
            ClassInfo c=new ClassInfo(name);
            model.classes.put(name,c);
            currentClass=c;
            n.f3.accept(this,a);
            currentClass=null;
            return (R)"";
        }

        if (pass == 2) {
            currentClass=model.getClass(name);
            n.f4.accept(this,a);
            currentClass=null;
            return (R)"";
        }

        if (pass == 4) {
            currentClass=model.getClass(name);
            n.f4.accept(this,a);
            currentClass=null;
            return (R)"";
        }

        return (R)"";
    }

    public R visit(ClassExtendsDeclaration n, A a) {
        String name=idText((Identifier)n.f1);
        String parent=idText((Identifier)n.f3);

        if (pass == 1) {
            ClassInfo c=new ClassInfo(name);
            c.parent=parent;
            model.classes.put(name,c);
            currentClass=c;
            n.f5.accept(this,a);
            currentClass=null;
            return (R)"";
        }

        if (pass == 2) {
            currentClass=model.getClass(name);
            n.f6.accept(this,a);
            currentClass=null;
            return (R)"";
        }

        if (pass == 4) {
            currentClass=model.getClass(name);
            n.f6.accept(this,a);
            currentClass=null;
            return (R)"";
        }

        return (R)"";
    }

    public R visit(VarDeclaration n, A a) {
        if (pass == 1 && currentClass != null && currentMethod == null) {
            String type=(String)n.f0.accept(this,a);
            String name=idText((Identifier)n.f1);
            currentClass.declaredFields.add(new FieldInfo(name,type,currentClass.name));
            return (R)"";
        }

        if (pass == 2 && currentMethod != null) {
            String type=(String)n.f0.accept(this,a);
            String name=idText((Identifier)n.f1);
            currentMethod.locals.put(name,type);
            return (R)"";
        }

        return (R)"";
    }

    /* -------------------- Pass 2: methods, params and locals -------------------- */

    public R visit(MethodDeclaration n, A a) {
        if (pass == 2) {
            String ret=(String)n.f1.accept(this,a);
            String name=idText((Identifier)n.f2);

            MethodInfo m=new MethodInfo(name,currentClass.name);
            m.returnType=ret;
            currentClass.declaredMethods.put(name,m);
            currentMethod=m;

            n.f4.accept(this,a);
            n.f7.accept(this,a);

            currentMethod=null;
            return (R)"";
        }

        if (pass == 4) {
            String name=idText((Identifier)n.f2);
            MethodInfo m=currentClass.declaredMethods.get(name);
            currentMethod=m;
            nextTemp=m.parameters.size()+m.locals.size()+1;

            StringBuilder body=new StringBuilder();
            Object x=n.f8.accept(this,a);
            if (x!=null) body.append(x.toString());
            Expr ret=(Expr)n.f10.accept(this,a);

            emit(currentClass.name+"_"+m.name+" ["+(m.parameters.size()+1)+"]\n");
            emit("BEGIN\n");
            if (body.length()>0) emit(body.toString());
            if (ret.prelude.length()>0) emit(ret.prelude);
            emit("RETURN "+ret.text+"\n");
            emit("END\n");

            currentMethod=null;
            return (R)"";
        }

        return (R)"";
    }

    public R visit(FormalParameterList n, A a) {
        n.f0.accept(this,a);
        n.f1.accept(this,a);
        return (R)"";
    }

    public R visit(FormalParameter n, A a) {
        if (pass == 2 && currentMethod != null) {
            String type=(String)n.f0.accept(this,a);
            String name=idText((Identifier)n.f1);
            currentMethod.parameters.put(name,type);
        }
        return (R)"";
    }

    public R visit(FormalParameterRest n, A a) {
        return n.f1.accept(this,a);
    }

    /* -------------------- Types -------------------- */

    public R visit(Type n, A a) {
        return n.f0.accept(this,a);
    }

    public R visit(ArrayType n, A a) { return (R)"int[]"; }
    public R visit(BooleanType n, A a) { return (R)"boolean"; }
    public R visit(IntegerType n, A a) { return (R)"int"; }

    /* -------------------- Statements -------------------- */

    public R visit(Statement n, A a) {
        return n.f0.accept(this,a);
    }

    public R visit(Block n, A a) {
        return n.f1.accept(this,a);
    }

    public R visit(AssignmentStatement n, A a) {
        if (pass != 4) return (R)"";
        String name=idText((Identifier)n.f0);
        Expr rhs=(Expr)n.f2.accept(this,a);
        Binding b=resolve(name);
        if (b == null) return (R)"";
        String p = rhs.prelude;
        if (!b.field)
            return (R)(p + "MOVE TEMP "+b.temp+" "+rhs.text+"\n");
        return (R)(p + "HSTORE TEMP 0 "+b.offset+" "+rhs.text+"\n");
    }

    public R visit(ArrayAssignmentStatement n, A a) {
        if (pass != 4) return (R)"";

        String name=idText((Identifier)n.f0);
        Expr index=(Expr)n.f2.accept(this,a);
        Expr value=(Expr)n.f5.accept(this,a);

        Binding b=resolve(name);
        Expr array;
        if (b != null && b.field) {
            FieldInfo ff = new FieldInfo(name, b.type, currentClass.name);
            ff.offset = b.offset;
            array = fieldRead(ff);
        } else if (b != null) {
            array = new Expr("TEMP "+b.temp,b.type);
        } else {
            array = new Expr("TEMP 0","int[]");
        }

        int ta=temp(), ti=temp(), ts=temp(), addr=temp();
        String p=array.prelude +
            "MOVE TEMP "+ta+" "+array.text+"\n" +
            index.prelude +
            "MOVE TEMP "+ti+" "+index.text+"\n" +
            "MOVE TEMP "+ts+" TIMES TEMP "+ti+" 4\n" +
            "MOVE TEMP "+addr+" PLUS TEMP "+ta+" TEMP "+ts+"\n" +
            value.prelude +
            "HSTORE TEMP "+addr+" 4 "+value.text+"\n";
        return (R)p;
    }

    public R visit(IfStatement n, A a) {
        return n.f0.accept(this,a);
    }

    public R visit(IfthenStatement n, A a) {
        if (pass != 4) return (R)"";
        Expr cond=(Expr)n.f2.accept(this,a);
        String end=label();
        Object x=n.f4.accept(this,a);
        String body=x==null?"":x.toString();
        return (R)(cond.prelude+"CJUMP "+cond.text+" "+end+"\n"+body+end+"\nNOOP\n");
    }

    public R visit(IfthenElseStatement n, A a) {
        if (pass != 4) return (R)"";
        Expr cond=(Expr)n.f2.accept(this,a);
        String els=label(), end=label();
        Object x=n.f4.accept(this,a);
        Object y=n.f6.accept(this,a);
        String tb=x==null?"":x.toString();
        String fb=y==null?"":y.toString();
        return (R)(cond.prelude+"CJUMP "+cond.text+" "+els+"\n"+
                   tb+
                   "JUMP "+end+"\n"+
                   els+"\n"+
                   fb+
                   end+"\nNOOP\n");
    }

    public R visit(WhileStatement n, A a) {
        if (pass != 4) return (R)"";
        Expr cond=(Expr)n.f2.accept(this,a);
        String start=label(), end=label();
        Object x=n.f4.accept(this,a);
        String body=x==null?"":x.toString();
        return (R)(start+"\n"+
                   cond.prelude+
                   "CJUMP "+cond.text+" "+end+"\n"+
                   body+
                   "JUMP "+start+"\n"+
                   end+"\nNOOP\n");
    }

    public R visit(PrintStatement n, A a) {
        if (pass != 4) return (R)"";
        Expr e=(Expr)n.f2.accept(this,a);
        return (R)(e.prelude+"PRINT "+e.text+"\n");
    }

    /* -------------------- Expressions -------------------- */

    public R visit(Expression n, A a) {
        return n.f0.accept(this,a);
    }

    public R visit(AndExpression n, A a) {
        Expr l=(Expr)n.f0.accept(this,a);
        Expr r=(Expr)n.f2.accept(this,a);
        return (R)(pass==4 ? makeAnd(l,r) : new Expr("", "boolean"));
    }

    public R visit(OrExpression n, A a) {
        Expr l=(Expr)n.f0.accept(this,a);
        Expr r=(Expr)n.f2.accept(this,a);
        return (R)(pass==4 ? makeOr(l,r) : new Expr("", "boolean"));
    }

    public R visit(CompareExpression n, A a) {
        Expr l=(Expr)n.f0.accept(this,a);
        Expr r=(Expr)n.f2.accept(this,a);
        return (R)makeBinary("LE",l,r,"boolean");
    }

    public R visit(neqExpression n, A a) {
        Expr l=(Expr)n.f0.accept(this,a);
        Expr r=(Expr)n.f2.accept(this,a);
        return (R)makeBinary("NE",l,r,"boolean");
    }

    public R visit(PlusExpression n, A a) {
        Expr l=(Expr)n.f0.accept(this,a);
        Expr r=(Expr)n.f2.accept(this,a);
        return (R)makeBinary("PLUS",l,r,"int");
    }

    public R visit(MinusExpression n, A a) {
        Expr l=(Expr)n.f0.accept(this,a);
        Expr r=(Expr)n.f2.accept(this,a);
        return (R)makeBinary("MINUS",l,r,"int");
    }

    public R visit(TimesExpression n, A a) {
        Expr l=(Expr)n.f0.accept(this,a);
        Expr r=(Expr)n.f2.accept(this,a);
        return (R)makeBinary("TIMES",l,r,"int");
    }

    public R visit(DivExpression n, A a) {
        Expr l=(Expr)n.f0.accept(this,a);
        Expr r=(Expr)n.f2.accept(this,a);
        return (R)makeBinary("DIV",l,r,"int");
    }

    public R visit(ArrayLookup n, A a) {
        Expr arr=(Expr)n.f0.accept(this,a);
        Expr idx=(Expr)n.f2.accept(this,a);
        return (R)arrayRead(arr,idx);
    }

    public R visit(ArrayLength n, A a) {
        Expr arr=(Expr)n.f0.accept(this,a);
        return (R)arrayLength(arr);
    }

    public R visit(MessageSend n, A a) {
        Expr recv=(Expr)n.f0.accept(this,a);
        String method=idText((Identifier)n.f2);
        List<Expr> args=new ArrayList<Expr>();
        if (n.f4.present()) {
            Object x=n.f4.node.accept(this,a);
            if (x instanceof List)
                args.addAll((List<Expr>)x);
        }
        return (R)messageSend(recv,method,args);
    }

    public R visit(ExpressionList n, A a) {
        List<Expr> list=new ArrayList<Expr>();
        list.add((Expr)n.f0.accept(this,a));
        for (Enumeration<Node> e=n.f1.elements(); e.hasMoreElements();)
            list.add((Expr)e.nextElement().accept(this,a));
        return (R)list;
    }

    public R visit(ExpressionRest n, A a) {
        return n.f1.accept(this,a);
    }

    public R visit(PrimaryExpression n, A a) {
        return n.f0.accept(this,a);
    }

    public R visit(IntegerLiteral n, A a) {
        return (R)new Expr((String)n.f0.accept(this,a),"int");
    }

    public R visit(TrueLiteral n, A a) {
        return (R)new Expr("1","boolean");
    }

    public R visit(FalseLiteral n, A a) {
        return (R)new Expr("0","boolean");
    }

    public R visit(Identifier n, A a) {
        String name=n.f0.tokenImage;

        if (pass != 4)
            return (R)name;

        Binding b=resolve(name);
        if (b == null)
            return (R)new Expr("0","int");

        if (!b.field)
            return (R)new Expr("TEMP "+b.temp,b.type);

        FieldInfo f=model.lookupField(currentClass.name,name);
        return (R)fieldRead(f);
    }

    public R visit(ThisExpression n, A a) {
        String type=currentClass==null?"Object":currentClass.name;
        return (R)new Expr("TEMP 0",type);
    }

    public R visit(ArrayAllocationExpression n, A a) {
        Expr size=(Expr)n.f3.accept(this,a);
        return (R)newArray(size);
    }

    public R visit(AllocationExpression n, A a) {
        String name=idText((Identifier)n.f1);
        return (R)newObject(name);
    }

    public R visit(NotExpression n, A a) {
        Expr x=(Expr)n.f1.accept(this,a);
        int t=temp();
        return (R)new Expr(
            "BEGIN\n" +
            x.prelude +
            "MOVE TEMP " + t + " " + x.text + "\n" +
            "RETURN NE TEMP " + t + " 1\n" +
            "END",
            "boolean");
    }

    public R visit(BracketExpression n, A a) {
        return n.f1.accept(this,a);
    }

    /* These are not needed by the translator, but returning their lexical
       contents makes the visitor complete for the generated AST. */
    public R visit(IdentifierList n, A a) {
        StringBuilder s=new StringBuilder();
        s.append(n.f0.accept(this,a));
        for (Enumeration<Node> e=n.f1.elements(); e.hasMoreElements();) {
            if (s.length()>0) s.append(",");
            s.append(e.nextElement().accept(this,a));
        }
        return (R)s.toString();
    }

    public R visit(IdentifierRest n, A a) {
        return n.f1.accept(this,a);
    }
}
