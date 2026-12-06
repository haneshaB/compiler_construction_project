import syntaxtree.*;
import visitor.*;

public class P3 {
   public static void main(String[] args) {
      try {
         Goal root = new MiniIRParser(System.in).Goal();
         GJDepthFirst<Void, Void> translator = new GJDepthFirst<Void, Void>();
         root.accept(translator, null);
         System.out.print(translator.getOutput());
      } catch (ParseException e) {
         System.out.println(e.toString());
      }
   }
}