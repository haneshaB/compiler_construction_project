package visitor;

import syntaxtree.*;
import java.util.Enumeration;

/**
 * Translates miniRA into SPIM-compatible MIPS assembly.
 *
 * miniRA procedure headers are [incomingArgs] [stackSlots] [maxOutgoingArgs].
 * SPILLEDARG indices are zero-based.  Incoming arguments beyond a3 are found
 * at the callee's entry frame pointer; all other spilled slots are in the
 * callee's frame, after its outgoing-argument area.
 */
public class GJDepthFirst<R, A> implements GJVisitor<R, A> {
    private final StringBuilder output = new StringBuilder();

    private int incomingArgs;
    private int incomingStackArgs;
    private int stackSlots;
    private int maxOutgoingArgs;
    private int outgoingStackArgs;
    private int frameBytes;
    private boolean mainProcedure;

    private void emit(String instruction) {
        output.append('\t').append(instruction).append('\n');
    }

    private void emitRaw(String line) {
        output.append(line).append('\n');
    }

    private static String image(NodeToken token) {
        return token.tokenImage;
    }

    private static String label(Label label) {
        return image(label.f0);
    }

    private static String register(Reg register) {
        return "$" + image((NodeToken) register.f0.choice);
    }

    private static String integer(IntegerLiteral literal) {
        return image(literal.f0);
    }

    private static int number(IntegerLiteral literal) {
        return Integer.parseInt(integer(literal));
    }

    private static String operator(Operator operator) {
        return image((NodeToken) operator.f0.choice);
    }

    private static Node simpleValue(SimpleExp expression) {
        return expression.f0.choice;
    }

    /**
     * Allocate the standard miniRA frame.
     *
     * The frame consists of the outgoing stack-argument area, all declared
     * SPILLEDARG slots, then the saved $fp/$ra pair (procedures) or saved $ra
     * (main).  The declared stack-slot count already includes slots associated
     * with incoming stack arguments, so those indices are not renumbered.
     */
    private void prepareFrame(int argsIn, int slots, int argsOut, boolean isMain) {
        incomingArgs = Math.max(0, argsIn);
        incomingStackArgs = Math.max(0, incomingArgs - 4);
        stackSlots = Math.max(0, slots);
        maxOutgoingArgs = Math.max(0, argsOut);
        outgoingStackArgs = Math.max(0, maxOutgoingArgs - 4);
        mainProcedure = isMain;

        if (stackSlots < incomingStackArgs) {
            throw new IllegalArgumentException(
                "stack slot count " + stackSlots +
                " is smaller than the number of incoming stack arguments " + incomingStackArgs
            );
        }

        long words = (long) outgoingStackArgs + stackSlots + (isMain ? 1L : 2L);
        long bytes = words * 4L;
        if (bytes > Integer.MAX_VALUE) {
            throw new IllegalArgumentException("stack frame is too large: " + bytes + " bytes");
        }
        frameBytes = (int) bytes;
    }

    private void adjustStackDown(int bytes) {
        if (bytes == 0) return;
        if (bytes <= 32767) {
            emit("addiu $sp, $sp, -" + bytes);
        } else {
            emit("li $at, " + bytes);
            emit("subu $sp, $sp, $at");
        }
    }

    private void adjustStackUp(int bytes) {
        if (bytes == 0) return;
        if (bytes <= 32767) {
            emit("addiu $sp, $sp, " + bytes);
        } else {
            emit("li $at, " + bytes);
            emit("addu $sp, $sp, $at");
        }
    }

    private void emitMemory(String instruction, String register, long offset, String base) {
        if (offset >= -32768L && offset <= 32767L) {
            emit(instruction + " " + register + ", " + offset + "(" + base + ")");
        } else {
            emit("li $at, " + offset);
            emit("addu $at, " + base + ", $at");
            emit(instruction + " " + register + ", 0($at)");
        }
    }

    private void emitMainPrologue() {
        emit("move $fp, $sp");
        adjustStackDown(frameBytes);
        emitMemory("sw", "$ra", -4L, "$fp");
    }

    private void emitMainEpilogue() {
        emitMemory("lw", "$ra", -4L, "$fp");
        emit("move $sp, $fp");
        emit("jr $ra");
    }

    private void emitProcedurePrologue() {
        emitMemory("sw", "$fp", -8L, "$sp");
        emit("move $fp, $sp");
        adjustStackDown(frameBytes);
        emitMemory("sw", "$ra", -4L, "$fp");
    }

    private void emitProcedureEpilogue() {
        emitMemory("lw", "$ra", -4L, "$fp");
        emitMemory("lw", "$v1", -8L, "$fp");
        emit("move $sp, $fp");
        emit("move $fp, $v1");
        emit("jr $ra");
    }

    /** Return the effective MIPS address of SPILLEDARG index. */
    private String spillAddress(int index) {
        if (index < 0 || index >= stackSlots) {
            throw new IllegalArgumentException(
                "SPILLEDARG " + index + " is outside the declared " + stackSlots + " stack slots"
            );
        }
        if (!mainProcedure && index < incomingStackArgs) {
            // PASSARG 1 in the caller is SPILLEDARG 0 in the callee.
            return ((long) index * 4L) + "($fp)";
        }
        // Keep the incoming-argument slot numbers in the frame layout.  The
        // outgoing area occupies the first outgoingStackArgs words.
        long offset = ((long) outgoingStackArgs + index) * 4L;
        return offset + "($sp)";
    }

    private void loadSimple(String destination, SimpleExp expression) {
        Node value = simpleValue(expression);
        if (value instanceof Reg) {
            String source = register((Reg) value);
            if (!destination.equals(source)) {
                emit("move " + destination + ", " + source);
            }
        } else if (value instanceof IntegerLiteral) {
            emit("li " + destination + ", " + integer((IntegerLiteral) value));
        } else if (value instanceof Label) {
            emit("la " + destination + ", " + label((Label) value));
        } else {
            throw new IllegalStateException("Unsupported SimpleExp: " + value.getClass().getName());
        }
    }

    private void emitBinary(String destination, BinOp expression) {
        String left = register(expression.f1);
        Node rightNode = simpleValue(expression.f2);
        String right;
        if (rightNode instanceof Reg) {
            right = register((Reg) rightNode);
        } else {
            loadSimple("$at", expression.f2);
            right = "$at";
        }

        String op = operator(expression.f0);
        switch (op) {
            case "LE":
                // left <= right  <=>  !(right < left)
                emit("slt " + destination + ", " + right + ", " + left);
                emit("xori " + destination + ", " + destination + ", 1");
                break;
            case "NE":
                emit("xor " + destination + ", " + left + ", " + right);
                emit("sltu " + destination + ", $zero, " + destination);
                break;
            case "PLUS":
                emit("addu " + destination + ", " + left + ", " + right);
                break;
            case "MINUS":
                emit("subu " + destination + ", " + left + ", " + right);
                break;
            case "TIMES":
                emit("mul " + destination + ", " + left + ", " + right);
                break;
            case "DIV":
                emit("div " + left + ", " + right);
                emit("mflo " + destination);
                break;
            default:
                throw new IllegalArgumentException("Unknown miniRA operator: " + op);
        }
    }

    private void emitAllocate(String destination, SimpleExp size) {
        // SPIM syscall 9: a0 is the requested byte count, v0 receives the
        // newly allocated address.  This follows the miniRA runtime convention.
        loadSimple("$a0", size);
        emit("li $v0, 9");
        emit("syscall");
        if (!"$v0".equals(destination)) {
            emit("move " + destination + ", $v0");
        }
    }

    private void emitPrint(SimpleExp value) {
        // SPIM syscall 1 prints an integer; syscall 11 emits the newline.
        loadSimple("$a0", value);
        emit("li $v0, 1");
        emit("syscall");
        emit("li $a0, 10");
        emit("li $v0, 11");
        emit("syscall");
    }

    @Override
    public R visit(Goal n, A argu) {
        prepareFrame(number(n.f2), number(n.f5), number(n.f8), true);

        emitRaw(".text");
        emitRaw(".globl main");
        emitRaw("main:");
        emitMainPrologue();
        n.f10.accept(this, argu);
        emitMainEpilogue();

        for (int i = 0; i < n.f13.size(); i++) {
            ((Procedure) n.f13.elementAt(i)).accept(this, argu);
        }

        emitRaw("");
        emitRaw(".data");
        emitRaw(".align 2");
        emitRaw("str_er: .asciiz \" ERROR: abnormal termination\\n\"");
        System.out.print(output.toString());
        return null;
    }

    @Override
    public R visit(Procedure n, A argu) {
        prepareFrame(number(n.f2), number(n.f5), number(n.f8), false);

        emitRaw("");
        emitRaw(".text");
        emitRaw(".globl " + label(n.f0));
        emitRaw(label(n.f0) + ":");
        emitProcedurePrologue();
        n.f10.accept(this, argu);
        emitProcedureEpilogue();
        return null;
    }

    @Override
    public R visit(StmtList n, A argu) {
        for (int i = 0; i < n.f0.size(); i++) {
            NodeSequence sequence = (NodeSequence) n.f0.elementAt(i);
            NodeOptional optionalLabel = (NodeOptional) sequence.elementAt(0);
            if (optionalLabel.present()) {
                emitRaw(label((Label) optionalLabel.node) + ":");
            }
            ((Stmt) sequence.elementAt(1)).accept(this, argu);
        }
        return null;
    }

    @Override
    public R visit(Stmt n, A argu) {
        n.f0.accept(this, argu);
        return null;
    }

    @Override
    public R visit(NoOpStmt n, A argu) {
        emit("nop");
        return null;
    }

    @Override
    public R visit(ErrorStmt n, A argu) {
        emit("la $a0, str_er");
        emit("li $v0, 4");
        emit("syscall");
        emit("li $v0, 10");
        emit("syscall");
        return null;
    }

    @Override
    public R visit(CJumpStmt n, A argu) {
        emit("beqz " + register(n.f1) + ", " + label(n.f2));
        return null;
    }

    @Override
    public R visit(JumpStmt n, A argu) {
        emit("j " + label(n.f1));
        return null;
    }

    @Override
    public R visit(HStoreStmt n, A argu) {
        emitMemory("sw", register(n.f3), Long.parseLong(integer(n.f2)), register(n.f1));
        return null;
    }

    @Override
    public R visit(HLoadStmt n, A argu) {
        emitMemory("lw", register(n.f1), Long.parseLong(integer(n.f3)), register(n.f2));
        return null;
    }

    @Override
    public R visit(MoveStmt n, A argu) {
        String destination = register(n.f1);
        Node expression = n.f2.f0.choice;
        if (expression instanceof HAllocate) {
            emitAllocate(destination, ((HAllocate) expression).f1);
        } else if (expression instanceof BinOp) {
            emitBinary(destination, (BinOp) expression);
        } else if (expression instanceof SimpleExp) {
            loadSimple(destination, (SimpleExp) expression);
        } else {
            throw new IllegalStateException("Unsupported MOVE expression: " + expression.getClass().getName());
        }
        return null;
    }

    @Override
    public R visit(PrintStmt n, A argu) {
        emitPrint(n.f1);
        return null;
    }

    @Override
    public R visit(ALoadStmt n, A argu) {
        int index = number(n.f2.f1);
        emitMemory("lw", register(n.f1), stackOffset(index), stackBase(index));
        return null;
    }

    @Override
    public R visit(AStoreStmt n, A argu) {
        int index = number(n.f1.f1);
        emitMemory("sw", register(n.f2), stackOffset(index), stackBase(index));
        return null;
    }

    private String stackBase(int index) {
        return (!mainProcedure && index < incomingStackArgs) ? "$fp" : "$sp";
    }

    private long stackOffset(int index) {
        if (index < 0 || index >= stackSlots) {
            throw new IllegalArgumentException(
                "SPILLEDARG " + index + " is outside the declared " + stackSlots + " stack slots"
            );
        }
        if (!mainProcedure && index < incomingStackArgs) {
            return (long) index * 4L;
        }
        return ((long) outgoingStackArgs + index) * 4L;
    }

    @Override
    public R visit(PassArgStmt n, A argu) {
        int index = number(n.f1);
        if (index < 1 || index > outgoingStackArgs) {
            throw new IllegalArgumentException(
                "PASSARG " + index + " exceeds the declared outgoing stack-argument area (" + outgoingStackArgs + ")"
            );
        }
        emitMemory("sw", register(n.f2), (long) (index - 1) * 4L, "$sp");
        return null;
    }

    @Override
    public R visit(CallStmt n, A argu) {
        Node target = simpleValue(n.f1);
        if (target instanceof Label) {
            emit("jal " + label((Label) target));
        } else if (target instanceof Reg) {
            emit("jalr " + register((Reg) target));
        } else if (target instanceof IntegerLiteral) {
            emit("li $at, " + integer((IntegerLiteral) target));
            emit("jalr $at");
        } else {
            throw new IllegalStateException("Unsupported CALL target: " + target.getClass().getName());
        }
        return null;
    }

    @Override
    public R visit(Exp n, A argu) {
        n.f0.accept(this, argu);
        return null;
    }

    @Override
    public R visit(HAllocate n, A argu) {
        emitAllocate("$v0", n.f1);
        return null;
    }

    @Override
    public R visit(BinOp n, A argu) {
        emitBinary("$v0", n);
        return null;
    }

    @Override public R visit(Operator n, A argu) { return null; }
    @Override public R visit(SpilledArg n, A argu) { return null; }
    @Override public R visit(SimpleExp n, A argu) { return null; }
    @Override public R visit(Reg n, A argu) { return null; }
    @Override public R visit(IntegerLiteral n, A argu) { return null; }
    @Override public R visit(Label n, A argu) { return null; }
    @Override public R visit(SpillInfo n, A argu) { return null; }
    @Override public R visit(SpillStatus n, A argu) { return null; }

    @Override
    public R visit(NodeList n, A argu) {
        for (Enumeration<Node> e = n.elements(); e.hasMoreElements();) {
            e.nextElement().accept(this, argu);
        }
        return null;
    }

    @Override
    public R visit(NodeListOptional n, A argu) {
        if (n.present()) {
            for (Enumeration<Node> e = n.elements(); e.hasMoreElements();) {
                e.nextElement().accept(this, argu);
            }
        }
        return null;
    }

    @Override
    public R visit(NodeOptional n, A argu) {
        return n.present() ? n.node.accept(this, argu) : null;
    }

    @Override
    public R visit(NodeSequence n, A argu) {
        for (Enumeration<Node> e = n.elements(); e.hasMoreElements();) {
            e.nextElement().accept(this, argu);
        }
        return null;
    }

    @SuppressWarnings("unchecked")
    @Override
    public R visit(NodeToken n, A argu) {
        return (R) n.tokenImage;
    }
}
