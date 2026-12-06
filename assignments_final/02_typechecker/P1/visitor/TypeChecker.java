package visitor;
import syntaxtree.*;
import java.util.*;
/** MiniJava semantic/type checker for Assignment 2. */
public class TypeChecker extends GJDepthFirst<Object, TypeChecker.Ctx> {
    static final String INT = "int";
    static final String BOOL = "boolean";
    static final String INTARR = "int[]";
    static final String STRINGARR = "String[]";

    static class SymbolNotFound extends RuntimeException {}
    static class TypeError extends RuntimeException {}

    static class Field { String name, type; Field(String n,String t){name=n;type=t;} }
    static class Method {
        String name, ret;
        LinkedHashMap<String,String> params = new LinkedHashMap<>();
        LinkedHashMap<String,String> locals = new LinkedHashMap<>();
        Method(String n,String r){name=n;ret=r;}
        String signature(){
            StringBuilder b=new StringBuilder("(");
            boolean first=true;
            for(String t:params.values()){ if(!first)b.append(','); b.append(t); first=false; }
            return b.append(")->").append(ret).toString();
        }
    }
    static class Cls {
        String name, parent;
        LinkedHashMap<String,Field> fields = new LinkedHashMap<>();
        LinkedHashMap<String,Method> methods = new LinkedHashMap<>();
        Cls(String n,String p){name=n;parent=p;}
    }
    static class Ctx {
        String cls;
        Method method;
        Ctx(String c, Method m){cls=c;method=m;}
    }
    final LinkedHashMap<String,Cls> classes = new LinkedHashMap<>();
    String mainClass;
    static String id(Identifier n){ return n.f0.tokenImage; }
    static String type(Type n){
        Node c=n.f0.choice;
        if(c instanceof IntegerType) return INT;
        if(c instanceof BooleanType) return BOOL;
        if(c instanceof ArrayType) return INTARR;
        return id((Identifier)c);
    }

    static List<Node> list(NodeListOptional n){
        List<Node> r=new ArrayList<>();
        for(Enumeration<Node> e=n.elements();e.hasMoreElements();) r.add(e.nextElement());
        return r;
    }

    void failSymbol(){ throw new SymbolNotFound(); }
    void failType(){ throw new TypeError(); }

    boolean isClassType(String t){ return classes.containsKey(t); }
    void validateType(String t){
        if(!(INT.equals(t)||BOOL.equals(t)||INTARR.equals(t)) && !isClassType(t)) failSymbol();
    }

    Cls cls(String n){
        Cls c=classes.get(n);
        if(c==null) failSymbol();
        return c;
    }

    Field lookupField(String cn,String name){
        Set<String> seen=new HashSet<>();
        while(cn!=null){
            if(!seen.add(cn)) failType();
            Cls c=cls(cn);
            Field f=c.fields.get(name);
            if(f!=null) return f;
            cn=c.parent;
        }
        return null;
    }

    Method lookupMethod(String cn,String name){
        Set<String> seen=new HashSet<>();
        while(cn!=null){
            if(!seen.add(cn)) failType();
            Cls c=cls(cn);
            Method m=c.methods.get(name);
            if(m!=null) return m;
            cn=c.parent;
        }
        return null;
    }

    String lookupVar(Ctx x,String name){
        if(x!=null && x.method!=null){
            String t=x.method.locals.get(name);
            if(t!=null) return t;
            t=x.method.params.get(name);
            if(t!=null) return t;
        }
        if(x!=null && x.cls!=null){
            Field f=lookupField(x.cls,name);
            if(f!=null) return f.type;
        }
        failSymbol(); return null;
    }

    boolean subtype(String a,String b){
        if(a.equals(b)) return true;
        if(!isClassType(a) || !isClassType(b)) return false;
        String c=a; Set<String> seen=new HashSet<>();
        while(c!=null){
            if(!seen.add(c)) failType();
            Cls cc=cls(c);
            c=cc.parent;
            if(b.equals(c)) return true;
        }
        return false;
    }

    void checkAllTypes(){
        for(Cls c:classes.values()){
            if(c.parent!=null && !classes.containsKey(c.parent)) failSymbol();
            for(Field f:c.fields.values()) validateType(f.type);
            for(Method m:c.methods.values()){
                validateType(m.ret);
                for(String t:m.params.values()) validateType(t);
                for(String t:m.locals.values()) validateType(t);
            }
        }
    }

    void checkCycles(){
        for(String start:classes.keySet()){
            Set<String> seen=new HashSet<>();
            String c=start;
            while(c!=null){
                if(!seen.add(c)) failType();
                Cls cc=classes.get(c);
                if(cc==null) failSymbol();
                c=cc.parent;
            }
        }
    }

    void checkOverrides(){
        for(Cls c:classes.values()){
            if(c.parent==null) continue;
            for(Method m:c.methods.values()){
                Method p=lookupMethod(c.parent,m.name);
                if(p==null) continue;
                // Overriding keeps parameter types invariant, but permits a
                // covariant (subtype) return type.
                if(m.params.size() != p.params.size())
                    failType();
                Iterator<String> childParams = m.params.values().iterator();
                Iterator<String> parentParams = p.params.values().iterator();
                while(childParams.hasNext()){
                    if(!childParams.next().equals(parentParams.next()))
                        failType();
                }
                if(!subtype(m.ret, p.ret))
                    failType();
            }
        }
    }

    void collectMain(MainClass n){
        String name=id(n.f1);
        if(mainClass!=null || classes.containsKey(name)) failType();
        mainClass=name;
        classes.put(name,new Cls(name,null));
    }

    void collectClass(ClassDeclaration n){
        String name=id(n.f1);
        if(classes.containsKey(name)) failType();
        Cls c=new Cls(name,null); classes.put(name,c);
        for(Node x:list(n.f3)){
            VarDeclaration v=(VarDeclaration)x;
            String vn=id(v.f1);
            if(c.fields.containsKey(vn)) failType();
            c.fields.put(vn,new Field(vn,type(v.f0)));
        }
        for(Node x:list(n.f4)) collectMethod(c,(MethodDeclaration)x);
    }

    void collectExt(ClassExtendsDeclaration n){
        String name=id(n.f1), parent=id(n.f3);
        if(classes.containsKey(name)) failType();
        Cls c=new Cls(name,parent); classes.put(name,c);
        for(Node x:list(n.f5)){
            VarDeclaration v=(VarDeclaration)x;
            String vn=id(v.f1);
            if(c.fields.containsKey(vn)) failType();
            c.fields.put(vn,new Field(vn,type(v.f0)));
        }
        for(Node x:list(n.f6)) collectMethod(c,(MethodDeclaration)x);
    }

    void collectMethod(Cls c,MethodDeclaration n){
        String name=id(n.f2);
        if(c.methods.containsKey(name)) failType();
        Method m=new Method(name,type(n.f1));
        if(n.f4.present()){
            FormalParameterList p=(FormalParameterList)n.f4.node;
            addParam(m,p.f0);
            for(Node x:list(p.f1)) addParam(m,((FormalParameterRest)x).f1);
        }
        for(Node x:list(n.f7)){
            VarDeclaration v=(VarDeclaration)x;
            String vn=id(v.f1);
            // Formals and locals share one method scope; a local may shadow a
            // field, but may not redeclare a formal of the same method.
            if(m.locals.containsKey(vn) || m.params.containsKey(vn)) failType();
            m.locals.put(vn,type(v.f0));
        }
        c.methods.put(name,m);
    }

    void addParam(Method m,FormalParameter p){
        String n=id(p.f1);
        if(m.params.containsKey(n)) failType();
        m.params.put(n,type(p.f0));
    }

    void checkMain(MainClass n){
        // The main argument is a declaration.  Its type is intentionally
        // outside the MiniJava value types, so using it will resolve first and
        // then be rejected by the surrounding expression/statement rule.
        Method main=new Method("main", "void");
        main.params.put(id(n.f11), STRINGARR);
        Ctx c=new Ctx(mainClass,main);
        n.f14.accept(this,c);
    }

    void checkClass(ClassDeclaration n){ checkMethods(id(n.f1),n.f4); }
    void checkClass(ClassExtendsDeclaration n){ checkMethods(id(n.f1),n.f6); }
    void checkMethods(String cn,NodeListOptional ms){
        Cls c=cls(cn);
        for(Node x:list(ms)){
            Method m=c.methods.get(id(((MethodDeclaration)x).f2));
            ((MethodDeclaration)x).accept(this,new Ctx(cn,m));
        }
    }

    @Override public Object visit(Goal n,Ctx a){
        try{
            // Phase 1: collect all declarations, so forward references work.
            n.f0.accept(this,null);
            for(Node x:list(n.f1)) x.accept(this,null);
            checkAllTypes();
            checkCycles();
            checkOverrides();
            // Phase 2: check bodies.
            checkMain((MainClass)n.f0);
            for(Node x:list(n.f1)) x.accept(this,new Ctx(null,null));
            System.out.println("Program type checked successfully");
            return null;
        }catch(SymbolNotFound e){ System.out.println("Symbol not found"); }
         catch(TypeError e){ System.out.println("Type error"); }
        return null;
    }

    @Override public Object visit(MainClass n,Ctx a){ collectMain(n); return null; }
    @Override public Object visit(TypeDeclaration n,Ctx a){
        if(n.f0.choice instanceof ClassDeclaration){
            if(a==null) collectClass((ClassDeclaration)n.f0.choice);
            else checkClass((ClassDeclaration)n.f0.choice);
        } else {
            if(a==null) collectExt((ClassExtendsDeclaration)n.f0.choice);
            else checkClass((ClassExtendsDeclaration)n.f0.choice);
        }
        return null;
    }

    @Override public Object visit(MethodDeclaration n,Ctx a){
        n.f8.accept(this,a);
        String got=(String)n.f10.accept(this,a);
        if(!subtype(got,a.method.ret)) failType();
        return null;
    }

    @Override public Object visit(Block n,Ctx a){ for(Node x:list(n.f1)) x.accept(this,a); return null; }

    @Override public Object visit(AssignmentStatement n,Ctx a){
        String lhs=lookupVar(a,id(n.f0));
        String rhs=(String)n.f2.accept(this,a);
        if(!subtype(rhs,lhs)) failType();
        return null;
    }

    @Override public Object visit(ArrayAssignmentStatement n,Ctx a){
        String lhs=lookupVar(a,id(n.f0));
        if(!INTARR.equals(lhs)) failType();
        String i=(String)n.f2.accept(this,a), v=(String)n.f5.accept(this,a);
        if(!INT.equals(i)||!INT.equals(v)) failType();
        return null;
    }

    @Override public Object visit(IfthenElseStatement n,Ctx a){
        if(!BOOL.equals((String)n.f2.accept(this,a))) failType();
        n.f4.accept(this,a); n.f6.accept(this,a); return null;
    }
    @Override public Object visit(IfthenStatement n,Ctx a){
        if(!BOOL.equals((String)n.f2.accept(this,a))) failType();
        n.f4.accept(this,a); return null;
    }
    @Override public Object visit(WhileStatement n,Ctx a){
        if(!BOOL.equals((String)n.f2.accept(this,a))) failType();
        n.f4.accept(this,a); return null;
    }
    @Override public Object visit(PrintStatement n,Ctx a){
        if(!INT.equals((String)n.f2.accept(this,a))) failType();
        return null;
    }

    @Override public Object visit(Expression n,Ctx a){ return n.f0.choice.accept(this,a); }
    @Override public Object visit(PrimaryExpression n,Ctx a){ return n.f0.choice.accept(this,a); }

    void bin(Object x,Object y,String expected,String result){
        if(!expected.equals(x)||!expected.equals(y)) failType();
    }
    @Override public Object visit(AndExpression n,Ctx a){ bin(n.f0.accept(this,a),n.f2.accept(this,a),BOOL,BOOL); return BOOL; }
    @Override public Object visit(OrExpression n,Ctx a){ bin(n.f0.accept(this,a),n.f2.accept(this,a),BOOL,BOOL); return BOOL; }
    @Override public Object visit(CompareExpression n,Ctx a){ bin(n.f0.accept(this,a),n.f2.accept(this,a),INT,BOOL); return BOOL; }
    @Override public Object visit(neqExpression n,Ctx a){
        String lhs = (String)n.f0.accept(this,a);
        String rhs = (String)n.f2.accept(this,a);
        boolean lhsPrimitive = INT.equals(lhs) || BOOL.equals(lhs) || INTARR.equals(lhs);
        boolean rhsPrimitive = INT.equals(rhs) || BOOL.equals(rhs) || INTARR.equals(rhs);
        if (lhsPrimitive || rhsPrimitive) {
            if (!lhs.equals(rhs)) failType();
        }
        else {
            if (!subtype(lhs,rhs) && !subtype(rhs,lhs)) failType();
        }
        return BOOL;
    }
    @Override public Object visit(PlusExpression n,Ctx a){ bin(n.f0.accept(this,a),n.f2.accept(this,a),INT,INT); return INT; }
    @Override public Object visit(MinusExpression n,Ctx a){ bin(n.f0.accept(this,a),n.f2.accept(this,a),INT,INT); return INT; }
    @Override public Object visit(TimesExpression n,Ctx a){ bin(n.f0.accept(this,a),n.f2.accept(this,a),INT,INT); return INT; }
    @Override public Object visit(DivExpression n,Ctx a){ bin(n.f0.accept(this,a),n.f2.accept(this,a),INT,INT); return INT; }
    @Override public Object visit(ArrayLookup n,Ctx a){
        String x=(String)n.f0.accept(this,a), i=(String)n.f2.accept(this,a);
        if(!INTARR.equals(x)||!INT.equals(i)) failType(); return INT;
    }
    @Override public Object visit(ArrayLength n,Ctx a){
        if(!INTARR.equals((String)n.f0.accept(this,a))) failType(); return INT;
    }

    @Override public Object visit(MessageSend n,Ctx a){
        String recv=(String)n.f0.accept(this,a);
        if(!isClassType(recv)) failType();
        Method m=lookupMethod(recv,id(n.f2));
        if(m==null) failSymbol();
        List<String> actual=new ArrayList<>();
        if(n.f4.present()){
            ExpressionList el=(ExpressionList)n.f4.node;
            actual.add((String)el.f0.accept(this,a));
            for(Node x:list(el.f1)) actual.add((String)((ExpressionRest)x).f1.accept(this,a));
        }
        if(actual.size()!=m.params.size()) failType();
        int i=0; for(String t:m.params.values()) if(!subtype(actual.get(i++),t)) failType();
        return m.ret;
    }

    @Override public Object visit(IntegerLiteral n,Ctx a){ return INT; }
    @Override public Object visit(TrueLiteral n,Ctx a){ return BOOL; }
    @Override public Object visit(FalseLiteral n,Ctx a){ return BOOL; }
    @Override public Object visit(Identifier n,Ctx a){ return lookupVar(a,id(n)); }
    @Override public Object visit(ThisExpression n,Ctx a){ if(a==null||a.cls==null||a.cls.equals(mainClass)) failType(); return a.cls; }
    @Override public Object visit(ArrayAllocationExpression n,Ctx a){
        if(!INT.equals((String)n.f3.accept(this,a))) failType(); return INTARR;
    }
    @Override public Object visit(AllocationExpression n,Ctx a){ String c=id(n.f1); if(!classes.containsKey(c)) failSymbol(); return c; }
    @Override public Object visit(NotExpression n,Ctx a){ if(!BOOL.equals((String)n.f1.accept(this,a))) failType(); return BOOL; }
    @Override public Object visit(BracketExpression n,Ctx a){ return n.f1.accept(this,a); }
}
