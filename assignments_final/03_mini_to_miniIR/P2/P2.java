import syntaxtree.*;
import visitor.*;
public class P2 {
    public static void main(String[] args) {
        try {
            Node root = new MiniJavaParser(System.in).Goal();

            GJDepthFirst.resetModel();

            root.accept(new GJDepthFirst<Object,Object>(1), null);
            root.accept(new GJDepthFirst<Object,Object>(2), null);
            root.accept(new GJDepthFirst<Object,Object>(3), null);
            root.accept(new GJDepthFirst<Object,Object>(4), null);

            System.out.print(GJDepthFirst.generatedOutput());
        } catch (ParseException e) {
            System.err.println(e.toString());
        } catch (RuntimeException e) {
            System.err.println(e.getMessage());
        }
    }
}
