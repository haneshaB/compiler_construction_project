import syntaxtree.Node;
import visitor.GJDepthFirst;

/** Entry point for the miniRA-to-MIPS translator. */
public final class P5 {
    private P5() { }

    public static void main(String[] args) {
        try {
            MiniRAParser parser = new MiniRAParser(System.in);
            Node program = parser.Goal();
            program.accept(new GJDepthFirst<Void, Void>(), null);
        } catch (ParseException e) {
            System.err.println(e.toString());
            System.exit(1);
        } catch (RuntimeException e) {
            System.err.println("miniRA translation failed: " + e.getMessage());
            System.exit(1);
        }
    }
}
