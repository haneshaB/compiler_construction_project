import java.io.PrintStream;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.Comparator;
import java.util.Enumeration;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Iterator;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.PriorityQueue;
import java.util.Set;

import syntaxtree.*;
import visitor.GJDepthFirst;

/**
 * microIR to miniRA translator.
 *
 * The front end uses the supplied JavaCC/JTB parser and a JTB depth-first
 * visitor.  Each procedure is then analysed with CFG-based liveness, and
 * temporaries are allocated with the Linear Scan register-allocation
 * algorithm.
 */
public class P4 {

    private static final List<String> CALLER_SAVED = Arrays.asList(
            "t0", "t1", "t2", "t3", "t4", "t5", "t6", "t7", "t8", "t9");
    private static final List<String> CALLEE_SAVED = Arrays.asList(
            "s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7");

    public static void main(String[] args) {
        try {
            Goal root = new microIRParser(System.in).Goal();
            Program program = (Program) root.accept(new IRBuilder(), null);
            String miniRA = new Translator().translate(program);
            System.out.print(miniRA);
        } catch (ParseException e) {
            System.err.println("microIR parse error: " + e.getMessage());
            System.exit(1);
        } catch (RuntimeException e) {
            System.err.println("microIR translation error: " + e.getMessage());
            System.exit(1);
        }
    }

    // ---------------------------------------------------------------------
    // Intermediate representation
    // ---------------------------------------------------------------------

    private static final class Atom {
        static final int TEMP = 0;
        static final int INTEGER = 1;
        static final int LABEL = 2;

        final int kind;
        final int temp;
        final String text;

        private Atom(int kind, int temp, String text) {
            this.kind = kind;
            this.temp = temp;
            this.text = text;
        }

        static Atom temp(int number) {
            return new Atom(TEMP, number, null);
        }

        static Atom integer(String value) {
            return new Atom(INTEGER, -1, value);
        }

        static Atom label(String value) {
            return new Atom(LABEL, -1, value);
        }
    }

    private static final class Expr {
        static final int SIMPLE = 0;
        static final int HALLOCATE = 1;
        static final int BINOP = 2;
        static final int CALL = 3;

        final int kind;
        final Atom first;
        final Atom second;
        final String operator;
        final List<Integer> arguments;

        private Expr(int kind, Atom first, Atom second, String operator,
                     List<Integer> arguments) {
            this.kind = kind;
            this.first = first;
            this.second = second;
            this.operator = operator;
            this.arguments = arguments;
        }

        static Expr simple(Atom value) {
            return new Expr(SIMPLE, value, null, null, Collections.<Integer>emptyList());
        }

        static Expr allocate(Atom size) {
            return new Expr(HALLOCATE, size, null, null, Collections.<Integer>emptyList());
        }

        static Expr binop(String operator, int left, Atom right) {
            return new Expr(BINOP, Atom.temp(left), right, operator,
                    Collections.<Integer>emptyList());
        }

        static Expr call(Atom target, List<Integer> arguments) {
            return new Expr(CALL, target, null, null,
                    new ArrayList<Integer>(arguments));
        }
    }

    private static final class IRStmt {
        final String kind;
        String label;
        int destination = -1;
        int firstTemp = -1;
        int secondTemp = -1;
        int offset = 0;
        String targetLabel;
        Atom value;
        Expr expression;

        private IRStmt(String kind) {
            this.kind = kind;
        }

        static IRStmt simple(String kind) {
            return new IRStmt(kind);
        }

        Set<Integer> uses() {
            Set<Integer> result = new LinkedHashSet<Integer>();
            if ("CJUMP".equals(kind)) {
                result.add(firstTemp);
            } else if ("HSTORE".equals(kind)) {
                result.add(firstTemp);
                result.add(secondTemp);
            } else if ("HLOAD".equals(kind)) {
                result.add(firstTemp);
            } else if ("PRINT".equals(kind) || "RETURN".equals(kind)) {
                addAtomUse(result, value);
            } else if ("MOVE".equals(kind)) {
                addExprUses(result, expression);
            }
            result.remove(-1);
            return result;
        }

        Set<Integer> definitions() {
            Set<Integer> result = new LinkedHashSet<Integer>();
            if ("HLOAD".equals(kind) || "MOVE".equals(kind)) {
                result.add(destination);
            }
            result.remove(-1);
            return result;
        }

        private static void addAtomUse(Set<Integer> result, Atom atom) {
            if (atom != null && atom.kind == Atom.TEMP) {
                result.add(atom.temp);
            }
        }

        private static void addExprUses(Set<Integer> result, Expr expression) {
            if (expression == null) {
                return;
            }
            if (expression.kind == Expr.SIMPLE || expression.kind == Expr.HALLOCATE) {
                addAtomUse(result, expression.first);
            } else if (expression.kind == Expr.BINOP) {
                addAtomUse(result, expression.first);
                addAtomUse(result, expression.second);
            } else if (expression.kind == Expr.CALL) {
                addAtomUse(result, expression.first);
                result.addAll(expression.arguments);
            }
        }
    }

    private static final class ProcedureIR {
        final String name;
        final int argumentCount;
        final boolean main;
        final List<IRStmt> statements;
        Atom returnValue;

        ProcedureIR(String name, int argumentCount, boolean main) {
            this.name = name;
            this.argumentCount = argumentCount;
            this.main = main;
            this.statements = new ArrayList<IRStmt>();
        }
    }

    private static final class Program {
        ProcedureIR main;
        final List<ProcedureIR> procedures = new ArrayList<ProcedureIR>();
    }

    // ---------------------------------------------------------------------
    // JTB visitor: converts the supplied syntax tree to the intermediate IR.
    // ---------------------------------------------------------------------

    private static final class IRBuilder extends GJDepthFirst<Object, Object> {

        @Override
        public Object visit(Goal node, Object argument) {
            Program program = new Program();
            ProcedureIR main = new ProcedureIR("MAIN", 0, true);
            main.statements.addAll((List<IRStmt>) node.f1.accept(this, null));
            program.main = main;

            for (Enumeration<Node> e = node.f3.elements(); e.hasMoreElements();) {
                ProcedureIR procedure = (ProcedureIR) e.nextElement().accept(this, null);
                program.procedures.add(procedure);
            }
            return program;
        }

        @Override
        public Object visit(Procedure node, Object argument) {
            String name = node.f0.f0.tokenImage;
            int argumentCount = integerValue(node.f2);
            ProcedureIR procedure = new ProcedureIR(name, argumentCount, false);
            Object body = node.f4.accept(this, null);
            StmtExpIR statementExpression = (StmtExpIR) body;
            procedure.statements.addAll(statementExpression.statements);

            IRStmt returnStatement = IRStmt.simple("RETURN");
            returnStatement.value = statementExpression.returnValue;
            procedure.statements.add(returnStatement);
            procedure.returnValue = statementExpression.returnValue;
            return procedure;
        }

        @Override
        public Object visit(StmtExp node, Object argument) {
            StmtExpIR result = new StmtExpIR();
            result.statements.addAll((List<IRStmt>) node.f1.accept(this, null));
            result.returnValue = (Atom) node.f3.accept(this, null);
            return result;
        }

        @Override
        public Object visit(StmtList node, Object argument) {
            List<IRStmt> result = new ArrayList<IRStmt>();
            NodeListOptional list = node.f0;
            for (Enumeration<Node> e = list.elements(); e.hasMoreElements();) {
                NodeSequence sequence = (NodeSequence) e.nextElement();
                NodeOptional optionalLabel = (NodeOptional) sequence.elementAt(0);
                Stmt statement = (Stmt) sequence.elementAt(1);

                IRStmt translated = (IRStmt) statement.accept(this, null);
                if (optionalLabel.present()) {
                    translated.label = ((Label) optionalLabel.node).f0.tokenImage;
                }
                result.add(translated);
            }
            return result;
        }

        @Override
        public Object visit(Stmt node, Object argument) {
            return node.f0.accept(this, null);
        }

        @Override
        public Object visit(NoOpStmt node, Object argument) {
            return IRStmt.simple("NOOP");
        }

        @Override
        public Object visit(ErrorStmt node, Object argument) {
            return IRStmt.simple("ERROR");
        }

        @Override
        public Object visit(CJumpStmt node, Object argument) {
            IRStmt result = IRStmt.simple("CJUMP");
            result.firstTemp = tempNumber(node.f1);
            result.targetLabel = node.f2.f0.tokenImage;
            return result;
        }

        @Override
        public Object visit(JumpStmt node, Object argument) {
            IRStmt result = IRStmt.simple("JUMP");
            result.targetLabel = node.f1.f0.tokenImage;
            return result;
        }

        @Override
        public Object visit(HStoreStmt node, Object argument) {
            IRStmt result = IRStmt.simple("HSTORE");
            result.firstTemp = tempNumber(node.f1);
            result.offset = integerValue(node.f2);
            result.secondTemp = tempNumber(node.f3);
            return result;
        }

        @Override
        public Object visit(HLoadStmt node, Object argument) {
            IRStmt result = IRStmt.simple("HLOAD");
            result.destination = tempNumber(node.f1);
            result.firstTemp = tempNumber(node.f2);
            result.offset = integerValue(node.f3);
            return result;
        }

        @Override
        public Object visit(MoveStmt node, Object argument) {
            IRStmt result = IRStmt.simple("MOVE");
            result.destination = tempNumber(node.f1);
            result.expression = (Expr) node.f2.accept(this, null);
            return result;
        }

        @Override
        public Object visit(PrintStmt node, Object argument) {
            IRStmt result = IRStmt.simple("PRINT");
            result.value = (Atom) node.f1.accept(this, null);
            return result;
        }

        @Override
        public Object visit(Exp node, Object argument) {
            Node choice = node.f0.choice;
            if (choice instanceof SimpleExp) {
                return Expr.simple((Atom) choice.accept(this, null));
            }
            return choice.accept(this, null);
        }

        @Override
        public Object visit(Call node, Object argument) {
            Atom target = (Atom) node.f1.accept(this, null);
            List<Integer> arguments = new ArrayList<Integer>();
            for (Enumeration<Node> e = node.f3.elements(); e.hasMoreElements();) {
                arguments.add(tempNumber((Temp) e.nextElement()));
            }
            return Expr.call(target, arguments);
        }

        @Override
        public Object visit(HAllocate node, Object argument) {
            return Expr.allocate((Atom) node.f1.accept(this, null));
        }

        @Override
        public Object visit(BinOp node, Object argument) {
            String operator = (String) node.f0.accept(this, null);
            int left = tempNumber(node.f1);
            Atom right = (Atom) node.f2.accept(this, null);
            return Expr.binop(operator, left, right);
        }

        @Override
        public Object visit(SimpleExp node, Object argument) {
            return node.f0.choice.accept(this, null);
        }

        @Override
        public Object visit(Temp node, Object argument) {
            return Atom.temp(integerValue(node.f1));
        }

        @Override
        public Object visit(IntegerLiteral node, Object argument) {
            return Atom.integer((String) node.f0.accept(this, null));
        }

        @Override
        public Object visit(Label node, Object argument) {
            return Atom.label((String) node.f0.accept(this, null));
        }

        @Override
        public Object visit(Operator node, Object argument) {
            return node.f0.choice.accept(this, null);
        }

        private static int tempNumber(Temp temp) {
            return integerValue(temp.f1);
        }

        private static int integerValue(IntegerLiteral integer) {
            return Integer.parseInt(integer.f0.tokenImage);
        }
    }

    private static final class StmtExpIR {
        final List<IRStmt> statements = new ArrayList<IRStmt>();
        Atom returnValue;
    }

    // ---------------------------------------------------------------------
    // Control-flow analysis and Linear Scan register allocation
    // ---------------------------------------------------------------------

    private static final class Interval {
        final int temporary;
        int start;
        int end;
        boolean crossesCall;
        String register;
        int spillSlot = -1;

        Interval(int temporary, int start, int end) {
            this.temporary = temporary;
            this.start = start;
            this.end = end;
        }
    }

    private static final class Location {
        final String register;
        final int stackSlot;

        private Location(String register, int stackSlot) {
            this.register = register;
            this.stackSlot = stackSlot;
        }

        static Location register(String register) {
            return new Location(register, -1);
        }

        static Location spill(int stackSlot) {
            return new Location(null, stackSlot);
        }

        boolean isSpilled() {
            return register == null;
        }
    }

    private static final class Allocation {
        final Map<Integer, Location> locations = new HashMap<Integer, Location>();
        final Set<String> usedCalleeSaved = new LinkedHashSet<String>();
        int frameSize;
        int maxCallArguments;
        boolean hasSpills;
        int stackBase;
        int spillCount;
        final Map<String, Integer> savedRegisterSlots = new LinkedHashMap<String, Integer>();
    }

    private static final class Translator {

        String translate(Program program) {
            StringBuilder output = new StringBuilder();
            output.append(translateProcedure(program.main));
            for (ProcedureIR procedure : program.procedures) {
                output.append(translateProcedure(procedure));
            }
            return output.toString();
        }

        private String translateProcedure(ProcedureIR procedure) {
            ProcedureAnalysis analysis = new ProcedureAnalysis(procedure);
            analysis.computeLiveness();
            Allocation allocation = allocate(procedure, analysis);
            return emitProcedure(procedure, analysis, allocation);
        }

        private Allocation allocate(ProcedureIR procedure, ProcedureAnalysis analysis) {
            Allocation allocation = new Allocation();
            allocation.maxCallArguments = analysis.maxCallArguments;

            // SPILLEDARG 0..(argc-5) are reserved for incoming stack
            // arguments. PASSARG storage is managed by the caller's
            // max-call-arguments header field, not by these local slots.
            int incomingStackArguments = Math.max(0, procedure.argumentCount - 4);
            allocation.stackBase = incomingStackArguments;

            List<Interval> intervals = analysis.buildIntervals(procedure.argumentCount);
            linearScan(intervals);

            int nextSpillSlot = allocation.stackBase;
            for (Interval interval : intervals) {
                if (interval.register != null) {
                    allocation.locations.put(interval.temporary,
                            Location.register(interval.register));
                    if (CALLEE_SAVED.contains(interval.register)) {
                        allocation.usedCalleeSaved.add(interval.register);
                    }
                } else {
                    interval.spillSlot = nextSpillSlot++;
                    allocation.locations.put(interval.temporary,
                            Location.spill(interval.spillSlot));
                    allocation.hasSpills = true;
                    allocation.spillCount++;
                }
            }

            int nextSavedSlot = nextSpillSlot;
            if (!procedure.main) {
                for (String register : CALLEE_SAVED) {
                    if (allocation.usedCalleeSaved.contains(register)) {
                        allocation.savedRegisterSlots.put(register, nextSavedSlot++);
                    }
                }
            }
            allocation.frameSize = nextSavedSlot;
            return allocation;
        }

        /**
         * Classical Linear Scan: sort intervals by start point, expire intervals
         * whose end precedes the current start, and allocate a free register.
         * Intervals live across a CALL are restricted to callee-saved registers;
         * all other intervals may use caller-saved or callee-saved registers.
         */
        private void linearScan(List<Interval> intervals) {
            Collections.sort(intervals, new Comparator<Interval>() {
                @Override
                public int compare(Interval left, Interval right) {
                    if (left.start != right.start) {
                        return Integer.compare(left.start, right.start);
                    }
                    if (left.end != right.end) {
                        return Integer.compare(left.end, right.end);
                    }
                    return Integer.compare(left.temporary, right.temporary);
                }
            });

            List<Interval> active = new ArrayList<Interval>();
            PriorityQueue<String> freeCaller = new PriorityQueue<String>(CALLER_SAVED);
            PriorityQueue<String> freeCallee = new PriorityQueue<String>(CALLEE_SAVED);

            for (Interval current : intervals) {
                expireOldIntervals(current.start, active, freeCaller, freeCallee);

                String freeRegister = takeFreeRegister(current, freeCaller, freeCallee);
                if (freeRegister != null) {
                    current.register = freeRegister;
                    active.add(current);
                    sortActive(active);
                    continue;
                }

                Interval spillCandidate = farthestEndingEligible(current, active);
                if (spillCandidate != null && spillCandidate.end > current.end) {
                    current.register = spillCandidate.register;
                    spillCandidate.register = null;
                    spillCandidate.spillSlot = -2;
                    active.remove(spillCandidate);
                    active.add(current);
                    sortActive(active);
                } else {
                    current.register = null;
                    current.spillSlot = -2;
                }
            }
        }

        private void expireOldIntervals(int currentStart, List<Interval> active,
                                        PriorityQueue<String> freeCaller,
                                        PriorityQueue<String> freeCallee) {
            Iterator<Interval> iterator = active.iterator();
            while (iterator.hasNext()) {
                Interval interval = iterator.next();
                if (interval.end < currentStart) {
                    if (CALLER_SAVED.contains(interval.register)) {
                        freeCaller.add(interval.register);
                    } else {
                        freeCallee.add(interval.register);
                    }
                    iterator.remove();
                }
            }
        }

        private String takeFreeRegister(Interval current,
                                        PriorityQueue<String> freeCaller,
                                        PriorityQueue<String> freeCallee) {
            if (current.crossesCall) {
                return freeCallee.isEmpty() ? null : freeCallee.remove();
            }
            if (!freeCaller.isEmpty()) {
                return freeCaller.remove();
            }
            return freeCallee.isEmpty() ? null : freeCallee.remove();
        }

        private Interval farthestEndingEligible(Interval current, List<Interval> active) {
            Interval candidate = null;
            for (Interval interval : active) {
                boolean eligible = current.crossesCall
                        ? CALLEE_SAVED.contains(interval.register)
                        : true;
                if (eligible && (candidate == null || interval.end > candidate.end)) {
                    candidate = interval;
                }
            }
            return candidate;
        }

        private void sortActive(List<Interval> active) {
            Collections.sort(active, new Comparator<Interval>() {
                @Override
                public int compare(Interval left, Interval right) {
                    return Integer.compare(left.end, right.end);
                }
            });
        }

        private String emitProcedure(ProcedureIR procedure,
                                     ProcedureAnalysis analysis,
                                     Allocation allocation) {
            StringBuilder output = new StringBuilder();
            output.append(procedure.name)
                    .append(" [").append(procedure.argumentCount).append("] [")
                    .append(allocation.frameSize).append("] [")
                    .append(allocation.maxCallArguments).append("]\n");

            // Save the callee-saved registers used by this procedure before
            // assigning incoming arguments to their allocated locations.
            for (Map.Entry<String, Integer> saved : allocation.savedRegisterSlots.entrySet()) {
                output.append("ASTORE SPILLEDARG ")
                        .append(saved.getValue()).append(' ')
                        .append(saved.getKey()).append('\n');
            }

            emitIncomingArguments(procedure, analysis, allocation, output);

            for (IRStmt statement : procedure.statements) {
                if (statement.label != null) {
                    output.append(statement.label).append('\n');
                }
                emitStatement(statement, allocation, output);
            }

            if (!procedure.main) {
                // The return value is already in v0.  Restoring saved registers
                // must not change the return register.
                for (Map.Entry<String, Integer> saved : allocation.savedRegisterSlots.entrySet()) {
                    output.append("ALOAD ").append(saved.getKey())
                            .append(" SPILLEDARG ").append(saved.getValue()).append('\n');
                }
            }

            output.append("END\n");
            output.append(allocation.hasSpills ? "// SPILLED\n" : "// NOTSPILLED\n");
            return output.toString();
        }

        private void emitIncomingArguments(ProcedureIR procedure,
                                           ProcedureAnalysis analysis,
                                           Allocation allocation,
                                           StringBuilder output) {
            if (procedure.main || analysis.liveInAtEntry.isEmpty()) {
                return;
            }

            for (int argument = 0; argument < procedure.argumentCount; argument++) {
                Location destination = allocation.locations.get(argument);
                if (destination == null || !analysis.liveInAtEntry.contains(argument)) {
                    continue;
                }

                if (argument < 4) {
                    copyRegisterToLocation("a" + argument, destination, output);
                } else {
                    output.append("ALOAD v0 SPILLEDARG ")
                            .append(argument - 4).append('\n');
                    copyRegisterToLocation("v0", destination, output);
                }
            }
        }

        private void copyRegisterToLocation(String source, Location destination,
                                            StringBuilder output) {
            if (destination.isSpilled()) {
                output.append("ASTORE SPILLEDARG ")
                        .append(destination.stackSlot).append(' ')
                        .append(source).append('\n');
            } else {
                output.append("MOVE ").append(destination.register)
                        .append(' ').append(source).append('\n');
            }
        }

        private void emitStatement(IRStmt statement, Allocation allocation,
                                   StringBuilder output) {
            if ("NOOP".equals(statement.kind) || "ERROR".equals(statement.kind)) {
                output.append(statement.kind).append('\n');
                return;
            }
            if ("JUMP".equals(statement.kind)) {
                output.append("JUMP ").append(statement.targetLabel).append('\n');
                return;
            }
            if ("CJUMP".equals(statement.kind)) {
                String condition = readTemp(statement.firstTemp, "v0", allocation, output);
                output.append("CJUMP ").append(condition).append(' ')
                        .append(statement.targetLabel).append('\n');
                return;
            }
            if ("HSTORE".equals(statement.kind)) {
                String base = readTemp(statement.firstTemp, "v0", allocation, output);
                String value = readTemp(statement.secondTemp,
                        "v0".equals(base) ? "v1" : "v0", allocation, output);
                output.append("HSTORE ").append(base).append(' ')
                        .append(statement.offset).append(' ').append(value).append('\n');
                return;
            }
            if ("HLOAD".equals(statement.kind)) {
                Location destination = location(statement.destination, allocation);
                String base = readTemp(statement.firstTemp, "v1", allocation, output);
                String target = destination.isSpilled() ? "v0" : destination.register;
                output.append("HLOAD ").append(target).append(' ')
                        .append(base).append(' ').append(statement.offset).append('\n');
                if (destination.isSpilled()) {
                    output.append("ASTORE SPILLEDARG ")
                            .append(destination.stackSlot).append(" v0\n");
                }
                return;
            }
            if ("PRINT".equals(statement.kind)) {
                String value = readAtom(statement.value, "v0", allocation, output);
                output.append("PRINT ").append(value).append('\n');
                return;
            }
            if ("MOVE".equals(statement.kind)) {
                emitMove(statement.destination, statement.expression, allocation, output);
                return;
            }
            if ("RETURN".equals(statement.kind)) {
                String value = readAtom(statement.value, "v0", allocation, output);
                output.append("MOVE v0 ").append(value).append('\n');
                return;
            }
            throw new IllegalStateException("Unknown IR statement kind: " + statement.kind);
        }

        private void emitMove(int destinationTemporary, Expr expression,
                              Allocation allocation, StringBuilder output) {
            Location destination = location(destinationTemporary, allocation);
            String target = destination.isSpilled() ? "v0" : destination.register;

            if (expression.kind == Expr.SIMPLE) {
                String source = readAtom(expression.first,
                        destination.isSpilled() ? "v1" : "v0", allocation, output);
                output.append("MOVE ").append(target).append(' ')
                        .append(source).append('\n');
            } else if (expression.kind == Expr.HALLOCATE) {
                String size = readAtom(expression.first, "v1", allocation, output);
                output.append("MOVE ").append(target)
                        .append(" HALLOCATE ").append(size).append('\n');
            } else if (expression.kind == Expr.BINOP) {
                String left = readAtom(expression.first, "v0", allocation, output);
                String right = readAtom(expression.second, "v1", allocation, output);
                output.append("MOVE ").append(target).append(' ')
                        .append(expression.operator).append(' ')
                        .append(left).append(' ').append(right).append('\n');
            } else if (expression.kind == Expr.CALL) {
                emitCall(expression, target, destination, allocation, output);
            }

            if (destination.isSpilled() && expression.kind != Expr.CALL) {
                output.append("ASTORE SPILLEDARG ")
                        .append(destination.stackSlot).append(" v0\n");
            }
        }

        private void emitCall(Expr call, String destinationRegister,
                              Location destination, Allocation allocation,
                              StringBuilder output) {
            for (int index = 0; index < call.arguments.size(); index++) {
                int argument = call.arguments.get(index);
                if (index < 4) {
                    String value = readTemp(argument, "v0", allocation, output);
                    output.append("MOVE a").append(index).append(' ')
                            .append(value).append('\n');
                } else {
                    String value = readTemp(argument, "v0", allocation, output);
                    output.append("PASSARG ").append(index - 3).append(' ')
                            .append(value).append('\n');
                }
            }

            String target = readAtom(call.first, "v0", allocation, output);
            output.append("CALL ").append(target).append('\n');

            if (destination.isSpilled()) {
                output.append("ASTORE SPILLEDARG ")
                        .append(destination.stackSlot).append(" v0\n");
            } else {
                output.append("MOVE ").append(destinationRegister).append(" v0\n");
            }
        }

        private String readAtom(Atom atom, String scratch,
                                Allocation allocation, StringBuilder output) {
            if (atom.kind == Atom.TEMP) {
                return readTemp(atom.temp, scratch, allocation, output);
            }
            return atom.text;
        }

        private String readTemp(int temporary, String scratch,
                                Allocation allocation, StringBuilder output) {
            Location location = location(temporary, allocation);
            if (!location.isSpilled()) {
                return location.register;
            }
            output.append("ALOAD ").append(scratch)
                    .append(" SPILLEDARG ").append(location.stackSlot).append('\n');
            return scratch;
        }

        private Location location(int temporary, Allocation allocation) {
            Location result = allocation.locations.get(temporary);
            if (result == null) {
                throw new IllegalStateException("TEMP " + temporary
                        + " has no allocation (used before definition?)");
            }
            return result;
        }
    }

    // ---------------------------------------------------------------------
    // CFG, liveness, and interval construction
    // ---------------------------------------------------------------------

    private static final class ProcedureAnalysis {
        final ProcedureIR procedure;
        final int instructionCount;
        final List<Set<Integer>> use = new ArrayList<Set<Integer>>();
        final List<Set<Integer>> def = new ArrayList<Set<Integer>>();
        final List<Set<Integer>> liveIn = new ArrayList<Set<Integer>>();
        final List<Set<Integer>> liveOut = new ArrayList<Set<Integer>>();
        final List<List<Integer>> successors = new ArrayList<List<Integer>>();
        final Set<Integer> liveInAtEntry = new LinkedHashSet<Integer>();
        int maxCallArguments;

        ProcedureAnalysis(ProcedureIR procedure) {
            this.procedure = procedure;
            this.instructionCount = procedure.statements.size();
            buildInstructionFacts();
            buildSuccessors();
        }

        private void buildInstructionFacts() {
            maxCallArguments = 0;
            for (IRStmt statement : procedure.statements) {
                use.add(statement.uses());
                def.add(statement.definitions());
                liveIn.add(new LinkedHashSet<Integer>());
                liveOut.add(new LinkedHashSet<Integer>());
                successors.add(new ArrayList<Integer>());
                if ("MOVE".equals(statement.kind)
                        && statement.expression.kind == Expr.CALL) {
                    maxCallArguments = Math.max(maxCallArguments,
                            statement.expression.arguments.size());
                }
            }
        }

        private void buildSuccessors() {
            Map<String, Integer> labels = new HashMap<String, Integer>();
            for (int index = 0; index < instructionCount; index++) {
                String label = procedure.statements.get(index).label;
                if (label != null) {
                    if (labels.put(label, index) != null) {
                        throw new IllegalArgumentException("Duplicate label: " + label);
                    }
                }
            }

            for (int index = 0; index < instructionCount; index++) {
                IRStmt statement = procedure.statements.get(index);
                if ("JUMP".equals(statement.kind)) {
                    addTarget(successors.get(index), labels, statement.targetLabel);
                } else if ("CJUMP".equals(statement.kind)) {
                    addTarget(successors.get(index), labels, statement.targetLabel);
                    if (index + 1 < instructionCount) {
                        successors.get(index).add(index + 1);
                    }
                } else if (!"ERROR".equals(statement.kind)
                        && !"RETURN".equals(statement.kind)) {
                    if (index + 1 < instructionCount) {
                        successors.get(index).add(index + 1);
                    }
                }
            }
        }

        private void addTarget(List<Integer> edges, Map<String, Integer> labels,
                               String label) {
            Integer target = labels.get(label);
            if (target == null) {
                throw new IllegalArgumentException("Undefined label: " + label);
            }
            edges.add(target);
        }

        void computeLiveness() {
            boolean changed;
            do {
                changed = false;
                for (int index = instructionCount - 1; index >= 0; index--) {
                    Set<Integer> newOut = new LinkedHashSet<Integer>();
                    for (Integer successor : successors.get(index)) {
                        newOut.addAll(liveIn.get(successor));
                    }

                    Set<Integer> newIn = new LinkedHashSet<Integer>(newOut);
                    newIn.removeAll(def.get(index));
                    newIn.addAll(use.get(index));

                    if (!newOut.equals(liveOut.get(index))
                            || !newIn.equals(liveIn.get(index))) {
                        liveOut.set(index, newOut);
                        liveIn.set(index, newIn);
                        changed = true;
                    }
                }
            } while (changed);

            if (instructionCount > 0) {
                liveInAtEntry.addAll(liveIn.get(0));
            }
        }

        List<Interval> buildIntervals(int argumentCount) {
            Map<Integer, int[]> ranges = new HashMap<Integer, int[]>();
            Set<Integer> crossesCalls = new HashSet<Integer>();

            for (int index = 0; index < instructionCount; index++) {
                Set<Integer> touched = new LinkedHashSet<Integer>();
                touched.addAll(use.get(index));
                touched.addAll(def.get(index));
                touched.addAll(liveIn.get(index));
                touched.addAll(liveOut.get(index));

                for (Integer temporary : touched) {
                    int[] range = ranges.get(temporary);
                    if (range == null) {
                        range = new int[] { index, index };
                        ranges.put(temporary, range);
                    }
                    range[0] = Math.min(range[0], index);
                    range[1] = Math.max(range[1], index);
                }

                IRStmt statement = procedure.statements.get(index);
                if ("MOVE".equals(statement.kind)
                        && statement.expression.kind == Expr.CALL) {
                    for (Integer temporary : liveIn.get(index)) {
                        if (liveOut.get(index).contains(temporary)) {
                            crossesCalls.add(temporary);
                        }
                    }
                }
            }

            List<Interval> result = new ArrayList<Interval>();
            for (Map.Entry<Integer, int[]> entry : ranges.entrySet()) {
                int temporary = entry.getKey();
                int start = entry.getValue()[0];
                int end = entry.getValue()[1];
                if (temporary < argumentCount && liveInAtEntry.contains(temporary)) {
                    start = -1;
                }
                Interval interval = new Interval(temporary, start, end);
                interval.crossesCall = crossesCalls.contains(temporary);
                result.add(interval);
            }
            return result;
        }
    }
}
