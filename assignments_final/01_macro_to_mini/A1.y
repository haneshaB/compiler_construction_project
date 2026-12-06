%{
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
extern int yylex(void);
void yyerror(const char *s);
typedef enum {
    NODE_WHILE,
    NODE_IF,
    NODE_IF_ELSE,
    NODE_IF_BRANCHES,
    NODE_ASSIGN,
    NODE_PRINT,
    NODE_INTEGER,
    NODE_IDENTIFIER,
    NODE_LENGTH,
    NODE_NEW_ARRAY,
    NODE_ARRAY_ACCESS,
    NODE_NEW_OBJECT,
    NODE_THIS,
    NODE_BLOCK,
    NODE_TRUE,
    NODE_FALSE,
    NODE_NOT,
    NODE_PLUS,
    NODE_MINUS,
    NODE_MULTIPLY,
    NODE_DIVIDE,
    NODE_METHOD_CALL,
    NODE_AND,
    NODE_OR,
    NODE_NEQ,
    NODE_LEQ,
    NODE_PAREN
} NodeType;
struct ASTList;
struct ASTNode{
    NodeType type;
    int number;
    char *string;
    struct ASTList *arguments;
    struct ASTNode *left;
    struct ASTNode *right;
};
struct ASTList{
    struct ASTNode *node;
    struct ASTList *next;
};
typedef struct MacroDefinition{
    char *name;
    struct ASTList *parameters;
    struct ASTNode *body;
    int isExpression;
    struct MacroDefinition *next;
} MacroDefinition;
MacroDefinition *macroList = NULL;
int getListLength(struct ASTList *list){
    int count = 0;
    while(list != NULL){
        count++;
        list = list->next;
    }
    return count;
}
void addMacro(char *name,struct ASTList *parameters,struct ASTNode *body,int isExpression){
    MacroDefinition *m = macroList;
    while(m != NULL){
        if(strcmp(m->name, name) == 0 && getListLength(m->parameters) == getListLength(parameters)){
            m->parameters = parameters;
            m->body = body;
            m->isExpression = isExpression;
            return;
        }
        m = m->next;
    }
    m = malloc(sizeof(MacroDefinition));
    m->name = strdup(name);
    m->parameters = parameters;
    m->body = body;
    m->isExpression = isExpression;
    m->next = macroList;
    macroList = m;
}

MacroDefinition *findMacro(char *name, int isExpression, int argCount){
    MacroDefinition *m = macroList;
    while(m != NULL){
        if(strcmp(m->name, name) == 0 && getListLength(m->parameters) == argCount){
            return m;
        }
        m = m->next;
    }
    return NULL;
}

struct ASTList *createListNode(struct ASTNode *node){
    struct ASTList *item = malloc(sizeof(struct ASTList));
    item->node = node;
    item->next = NULL;
    return item;
}

void appendList(struct ASTList *list, struct ASTNode *node){
    if(!list){
        return;
    }
    while(list->next != NULL){
        list = list->next;
    }
    list->next = createListNode(node);
}

struct ASTNode *createBinaryNode(NodeType type,struct ASTNode *left,struct ASTNode *right){
    struct ASTNode *node = malloc(sizeof(struct ASTNode));
    node->type = type;
    node->number = 0;
    node->arguments = NULL;
    node->string = NULL;
    node->left = left;
    node->right = right;
    return node;
}

struct ASTNode *createIntegerNode(int value){
    struct ASTNode *node = malloc(sizeof(struct ASTNode));
    node->type = NODE_INTEGER;
    node->number = value;
    node->arguments = NULL;
    node->string = NULL;
    node->left = NULL;
    node->right = NULL;
    return node;
}

struct ASTNode *createIdentifierNode(char *name){
    struct ASTNode *node = malloc(sizeof(struct ASTNode));
    node->type = NODE_IDENTIFIER;
    node->number = 0;
    node->string = strdup(name);
    node->arguments = NULL;
    node->left = NULL;
    node->right = NULL;
    return node;
}

struct ASTNode *createBooleanNode(NodeType type){
    struct ASTNode *node = malloc(sizeof(struct ASTNode));
    node->type = type;
    node->number = 0;
    node->arguments = NULL;
    node->string = NULL;
    node->left = NULL;
    node->right = NULL;
    return node;
}

struct ASTNode *createUnaryNode(NodeType type,struct ASTNode *child){
    struct ASTNode *node = malloc(sizeof(struct ASTNode));
    node->type = type;
    node->number = 0;
    node->string = NULL;
    node->arguments = NULL;
    node->left = child;
    node->right = NULL;
    return node;
}

struct ASTNode *createSimpleNode(NodeType type){
    struct ASTNode *node = malloc(sizeof(struct ASTNode));
    node->type = type;
    node->number = 0;
    node->string = NULL;
    node->arguments = NULL;
    node->left = NULL;
    node->right = NULL;
    return node;
}

struct ASTNode *createMethodCallNode(struct ASTNode *object, char *methodName, struct ASTList *arguments){
    struct ASTNode *node = malloc(sizeof(struct ASTNode));
    node->type = NODE_METHOD_CALL;
    node->number = 0;
    node->string = strdup(methodName);
    node->arguments = arguments;
    node->left = object;
    node->right = NULL;
    return node;
}

struct ASTNode *createBlockNode(struct ASTList *statements){
    struct ASTNode *node = malloc(sizeof(struct ASTNode));
    node->type = NODE_BLOCK;
    node->number = 0;
    node->string = NULL;
    node->arguments = statements;
    node->left = NULL;
    node->right = NULL;
    return node;
}

struct ASTNode *cloneNode(struct ASTNode *node){
    if(node == NULL){
        return NULL;
    }
    struct ASTNode *copy = malloc(sizeof(struct ASTNode));
    copy->type = node->type;
    copy->number = node->number;
    copy->string = node->string ? strdup(node->string) : NULL;
    copy->left = cloneNode(node->left);
    copy->right = cloneNode(node->right);
    copy->arguments = NULL;
    struct ASTList *p = node->arguments;
    while(p != NULL){
        if(copy->arguments == NULL){
            copy->arguments = createListNode(cloneNode(p->node));
        }
        else{
            appendList(copy->arguments, cloneNode(p->node));
        }
        p = p->next;
    }
    return copy;
}
struct ASTNode *substituteNode(struct ASTNode *node, struct ASTList *parameters, struct ASTList *arguments){
    if(node == NULL){
        return NULL;
    }
    if(node->type == NODE_IDENTIFIER){
        struct ASTList *p = parameters;
        struct ASTList *a = arguments;
        while(p != NULL && a != NULL){
            if(p->node && p->node->string && strcmp(node->string, p->node->string) == 0){
                return cloneNode(a->node);
            }
            p = p->next;
            a = a->next;
        }
    }
    struct ASTNode *copy = malloc(sizeof(struct ASTNode));
    copy->type = node->type;
    copy->number = node->number;
    copy->string = node->string ? strdup(node->string) : NULL;
    copy->left = substituteNode(node->left, parameters, arguments);
    copy->right = substituteNode(node->right, parameters, arguments);
    copy->arguments = NULL;
    
    struct ASTList *p = node->arguments;
    while(p != NULL){
        struct ASTNode *child = substituteNode(p->node, parameters, arguments);
        if(copy->arguments == NULL){
            copy->arguments = createListNode(child);
        }
        else{
            appendList(copy->arguments, child);
        }
        p = p->next;
    }
    return copy;
}

struct ASTList *createParameterList(char *first, char *second, char *third, struct ASTList *rest) {
    struct ASTList *list = NULL;
    if(first != NULL){
        list = createListNode(createIdentifierNode(first));
    }
    if(second != NULL){
        if(list == NULL){
            list = createListNode(createIdentifierNode(second));
        }
        else{
            appendList(list, createIdentifierNode(second));
        }
    }
    if(third != NULL){
        if(list == NULL){
            list = createListNode(createIdentifierNode(third));
        }
        else{
            appendList(list, createIdentifierNode(third));
        }
    }
    if(rest != NULL){
        struct ASTList *p = rest;
        while(p != NULL){
            if (list == NULL){
                list = createListNode(cloneNode(p->node));
            }
            else{
                appendList(list, cloneNode(p->node));
            }
            p = p->next;
        }
    }
    return list;
}
char *astToString(struct ASTNode *node);
char *binaryOpToString(struct ASTNode *node, const char *op) {
    if(!node){
        return strdup("");
    }
    char *left = astToString(node->left);
    char *right = astToString(node->right);
    char *res = malloc(strlen(left)+strlen(right)+strlen(op)+5);
    sprintf(res, "%s%s%s", left, op, right);
    free(left); free(right);
    return res;
}

char *astListToString(struct ASTList *list, const char *sep) {
    if(list == NULL){
        return strdup("");
    }
    size_t len = 0;
    struct ASTList *p = list;
    while(p != NULL){
        char *s = astToString(p->node);
        len += strlen(s) + (sep ? strlen(sep) : 0);
        free(s);
        p = p->next;
    }
    char *res = malloc(len + 1);
    res[0] = '\0';
    p = list;
    int first = 1;
    while(p != NULL){
        if(!first && sep && strlen(sep)>0){
            strcat(res, sep);
        }
        char *s = astToString(p->node);
        strcat(res, s);
        free(s);
        first = 0;
        p = p->next;
    }
    return res;
}

char *astToString(struct ASTNode *node) {
    if(node == NULL){
        return strdup("");
    }
    switch(node->type){
        case NODE_INTEGER:{
            char buf[32];
            sprintf(buf, "%d", node->number);
            return strdup(buf);
        }
        case NODE_IDENTIFIER:
            return strdup(node->string ? node->string : "");
        case NODE_TRUE:
            return strdup("true ");
        case NODE_FALSE:
            return strdup("false ");
        case NODE_THIS:
            return strdup("this ");
        case NODE_PRINT: {
            char *expr = astToString(node->left);
            char *res = malloc(strlen(expr) + 64);
            sprintf(res, "System.out.println ( %s ) ; \n", expr);
            free(expr);
            return res;
        }
        case NODE_ASSIGN:{
            char *lhs = astToString(node->left);
            char *rhs = astToString(node->right);
            char *res = malloc(strlen(lhs) + strlen(rhs) + 64);
            if(node->left && node->left->type == NODE_ARRAY_ACCESS){
                sprintf(res, "%s= %s ; \n", lhs, rhs);
            }
            else{
                sprintf(res, "%s = %s ; \n", lhs, rhs);
            }
            free(lhs); free(rhs);
            return res;
        }
        case NODE_ARRAY_ACCESS:{
            char *arr = astToString(node->left);
            char *idx = astToString(node->right);
            char *res = malloc(strlen(arr) + strlen(idx) + 64);
            sprintf(res, "%s [ %s ] ", arr, idx);
            free(arr); free(idx);
            return res;
        }
        case NODE_IF:{
            char *cond = astToString(node->left);
            char *body = astToString(node->right);
            char *res = malloc(strlen(cond) + strlen(body) + 64);
            sprintf(res, "if( %s ) %s", cond, body);
            free(cond); free(body);
            return res;
        }
        case NODE_IF_ELSE:{
            char *cond = astToString(node->left);
            char *then_stmt = astToString(node->right ? node->right->left : NULL);
            char *else_stmt = astToString(node->right ? node->right->right : NULL);
            char *res = malloc(strlen(cond) + strlen(then_stmt) + strlen(else_stmt) + 64);
            sprintf(res, "if( %s ) %selse %s", cond, then_stmt, else_stmt);
            free(cond); free(then_stmt); free(else_stmt);
            return res;
        }
        case NODE_WHILE:{
            char *cond = astToString(node->left);
            char *body = astToString(node->right);
            char *res = malloc(strlen(cond) + strlen(body) + 64);
            sprintf(res, "while ( %s ) %s", cond, body);
            free(cond); free(body);
            return res;
        }
        case NODE_BLOCK:{
            char *stmts = astListToString(node->arguments, "");
            char *res = malloc(strlen(stmts) + 64);
            sprintf(res, "{ \n%s\n}\n", stmts);
            free(stmts);
            return res;
        }
        case NODE_NOT:{
            char *expr = astToString(node->left);
            char *res = malloc(strlen(expr) + 64);
            sprintf(res, "! %s", expr);
            free(expr);
            return res;
        }
        case NODE_PAREN:{
            char *expr = astToString(node->left);
            char *res = malloc(strlen(expr) + 16);
            sprintf(res, "( %s ) ", expr);
            free(expr);
            return res;
        }
        case NODE_LENGTH:{
            char *expr = astToString(node->left);
            char *res = malloc(strlen(expr) + 64);
            sprintf(res, "%s . length ", expr);
            free(expr);
            return res;
        }
        case NODE_NEW_ARRAY:{
            char *expr = astToString(node->left);
            char *res = malloc(strlen(expr) + 64);
            sprintf(res, "new int [ %s ] ", expr);
            free(expr);
            return res;
        }
        case NODE_NEW_OBJECT:{
            char *cls = astToString(node->left);
            char *res = malloc(strlen(cls) + 64);
            sprintf(res, "new %s ( ) ", cls);
            free(cls);
            return res;
        }
        case NODE_METHOD_CALL:{
            if(node->left != NULL){
                char *obj = astToString(node->left);
                char *args = astListToString(node->arguments, " , ");
                char *res = malloc(strlen(obj) + (node->string ? strlen(node->string) : 0) + strlen(args) + 64);
                sprintf(res, "%s . %s ( %s ) ", obj, node->string ? node->string : "", args);
                free(obj); free(args);
                return res;
            } 
            else{
                char *args = astListToString(node->arguments, " , ");
                char *res = malloc(strlen(node->string ? node->string : "") + strlen(args) + 64);
                sprintf(res, "%s ( %s ) ", node->string ? node->string : "", args);
                free(args);
                return res;
            }
        }
        case NODE_PLUS:
            return binaryOpToString(node, " + ");
        case NODE_MINUS:
            return binaryOpToString(node, " - ");
        case NODE_MULTIPLY:
            return binaryOpToString(node, " * ");
        case NODE_DIVIDE:
            return binaryOpToString(node, " / ");
        case NODE_AND:
            return binaryOpToString(node, " && ");
        case NODE_OR:
            return binaryOpToString(node, " || ");
        case NODE_NEQ:
            return binaryOpToString(node, " != ");
        case NODE_LEQ:
            return binaryOpToString(node, " <= ");
        default:
            return strdup("");
    }
}
%}
%union{
    int number;
    char *string;
    struct ASTNode *node;
    struct ASTList *list;
}
%token CLASS
%token <string>IDENTIFIER
%token PUBLIC
%token VOID
%token MAIN
%token STATIC
%token SYS_OUT
%token EXTENDS
%token STRING
%token RETURN
%token INT
%token BOOL
%token IF
%token ELSE
%token WHILE
%token LENGTH
%token TRUE
%token FALSE
%token THIS
%token NEQ
%token NEW
%token AND
%token OR
%token LEQ
%token DEFINE_EXPR
%token DEFINE_EXPR0
%token DEFINE_EXPR1
%token DEFINE_EXPR2
%token DEFINE_STMT
%token DEFINE_STMT0
%token DEFINE_STMT1
%token DEFINE_STMT2
%token <number>INTEGER_LITERAL
%type<string> Goal MainClass TypeDeclaration TypeDeclarationList
%type<string> VariableDeclaration VariableDeclarationList
%type<string> MethodDeclaration MethodDeclarationList
%type<string> OptionalInParamsDecList InParamsDecList Type
%type<node> Statement
%type<list> StatementList
%type<node> PrimaryExpression
%type<node> Expression
%type<list> ExpressionList
%type<list> OptionalExpressionList
%type<list> MacroIdentifierRestList
%type<node> MacroDefinition
%type<node> MacroDefExpression
%type<node> MacroDefStatement
%%
Goal : 
    MacroDefinitionList MainClass TypeDeclarationList{
        printf("%s%s\n", $2, $3 ? $3 : "");
    };
TypeDeclarationList : 
    {
        $$ = strdup("");
    }
    | TypeDeclarationList TypeDeclaration {
        char *res = malloc(strlen($1) + strlen($2) + 1);
        sprintf(res, "%s%s", $1, $2);
        free($1); free($2);
        $$ = res;
    };
MacroDefinitionList :
    {}
    | MacroDefinitionList MacroDefinition {
    };

MainClass : 
    CLASS IDENTIFIER '{' PUBLIC STATIC VOID MAIN '(' STRING '[' ']' IDENTIFIER ')' '{' SYS_OUT '(' Expression ')' ';' '}' '}'{
    char *exprStr = astToString($17);
    char *res = malloc(strlen($2) + strlen($12) + strlen(exprStr) + 128);
    sprintf(res, "class %s{ \npublic static void main ( String [ ] %s ){ \nSystem.out.println ( %s ) ;\n }\n}\n", $2, $12, exprStr);
    free(exprStr);
    $$ = res;
    };

TypeDeclaration : CLASS IDENTIFIER '{' VariableDeclarationList MethodDeclarationList '}'{
                char *res = malloc(strlen($2) + strlen($4) + strlen($5) + 64);
                sprintf(res, "class %s{ \n%s%s\n}\n", $2, $4, $5);
                $$ = res;
            }
            | CLASS IDENTIFIER EXTENDS IDENTIFIER '{' VariableDeclarationList MethodDeclarationList '}'{
                char *res = malloc(strlen($2) + strlen($4) + strlen($6) + strlen($7) + 64);
                sprintf(res, "class %s extends %s{ \n%s%s\n}\n", $2, $4, $6, $7);
                $$ = res;
            };

VariableDeclarationList : 
                {
                    $$ = strdup("");
                }
                | VariableDeclarationList VariableDeclaration{
                    char *res = malloc(strlen($1) + strlen($2) + 1);
                    sprintf(res, "%s%s", $1, $2);
                    free($1); free($2);
                    $$ = res;
                };

VariableDeclaration : Type IDENTIFIER ';'{
    char *res = malloc(strlen($1) + strlen($2) + 16);
    sprintf(res, "%s%s ; \n", $1, $2);
    $$ = res;
                };

MethodDeclarationList : 
                {
                    $$ = strdup("");
                }
                | MethodDeclarationList MethodDeclaration{
                    char *res = malloc(strlen($1) + strlen($2) + 16);
                    sprintf(res, "%s\n%s", $1, $2);
                    free($1); free($2);
                    $$ = res;
                };
MethodDeclaration : 
    PUBLIC Type IDENTIFIER '(' OptionalInParamsDecList ')' '{' VariableDeclarationList StatementList RETURN Expression ';' '}'{
        char *stmtStr = astListToString($9, "");
        char *exprStr = astToString($11);
        char *res = malloc(strlen($2) + strlen($3) + strlen($5) + strlen($8) + strlen(stmtStr) + strlen(exprStr) + 128);
        sprintf(res, "public %s%s ( %s ){ \n%s%sreturn %s ; \n}\n", $2, $3, $5, $8, stmtStr, exprStr);
        free(stmtStr); free(exprStr);
        $$ = res;
    };

OptionalInParamsDecList :
    {
        $$ = strdup("");
    }
    | InParamsDecList{
        $$ = $1;
    };

InParamsDecList :
    Type IDENTIFIER{
        char *res = malloc(strlen($1) + strlen($2) + 16);
        sprintf(res, "%s%s", $1, $2);
        $$ = res;
    }
    | InParamsDecList ',' Type IDENTIFIER{
        char *res = malloc(strlen($1) + strlen($3) + strlen($4) + 16);
        sprintf(res, "%s , %s%s", $1, $3, $4);
        free($1);
        $$ = res;
    };

Type :
    INT '[' ']'{
        $$ = strdup("int [] ");
    }
    | BOOL{
        $$ = strdup("boolean ");
    }
    | INT{
        $$ = strdup("int ");
    }
    | IDENTIFIER{
        char *res = malloc(strlen($1) + 4);
        sprintf(res, "%s ", $1);
        $$ = res;
    };

StatementList :
    {
        $$ = NULL;
    }
    | Statement{
        $$ = createListNode($1);
    }
    | StatementList Statement{
        appendList($1, $2);
        $$ = $1;
    };

Statement :
    '{' StatementList '}'{
        $$ = createBlockNode($2);
    }
    | SYS_OUT '(' Expression ')' ';'{
        $$ = createUnaryNode(NODE_PRINT, $3);
    }
    | IDENTIFIER '=' Expression ';'{
        struct ASTNode *variable = createIdentifierNode($1);
        $$ = createBinaryNode(NODE_ASSIGN, variable, $3);
    }
    | IDENTIFIER '[' Expression ']' '=' Expression ';'{
        struct ASTNode *array = createIdentifierNode($1);
        struct ASTNode *access = createBinaryNode(NODE_ARRAY_ACCESS, array, $3);
        $$ = createBinaryNode(NODE_ASSIGN, access, $6);
    }
    | IF '(' Expression ')' Statement{
        $$ = createBinaryNode(NODE_IF, $3, $5);
    }
    | IF '(' Expression ')' Statement ELSE Statement{
        struct ASTNode *branches = createBinaryNode(NODE_IF_BRANCHES, $5, $7);
        $$ = createBinaryNode(NODE_IF_ELSE, $3, branches);
    }
    | WHILE '(' Expression ')' Statement{
        $$ = createBinaryNode(NODE_WHILE, $3, $5);
    }
    | IDENTIFIER '(' OptionalExpressionList ')' ';'{
        int argCount = getListLength($3);
        MacroDefinition *m = findMacro($1, 0, argCount);
        if(m != NULL){
            $$ = substituteNode(m->body, m->parameters, $3);
        }
        else{
            yyerror("Undefined statement macro");
        }
    };

OptionalExpressionList :
    {
        $$ = NULL;
    }
    | ExpressionList{
        $$ = $1;
    };

ExpressionList :
    Expression{
        $$ = createListNode($1);
    }
    | ExpressionList ',' Expression{
        appendList($1, $3);
        $$ = $1;
    };

Expression :
    PrimaryExpression AND PrimaryExpression{
        $$ = createBinaryNode(NODE_AND, $1, $3);
    }
    | PrimaryExpression OR PrimaryExpression{
        $$ = createBinaryNode(NODE_OR, $1, $3);
    }
    | PrimaryExpression NEQ PrimaryExpression{
        $$ = createBinaryNode(NODE_NEQ, $1, $3);
    }
    | PrimaryExpression LEQ PrimaryExpression{
        $$ = createBinaryNode(NODE_LEQ, $1, $3);
    }
    | PrimaryExpression '+' PrimaryExpression{
        $$ = createBinaryNode(NODE_PLUS, $1, $3);
    }
    | PrimaryExpression '-' PrimaryExpression{
        $$ = createBinaryNode(NODE_MINUS, $1, $3);
    }
    | PrimaryExpression '*' PrimaryExpression{
        $$ = createBinaryNode(NODE_MULTIPLY, $1, $3);
    }
    | PrimaryExpression '/' PrimaryExpression{
        $$ = createBinaryNode(NODE_DIVIDE, $1, $3);
    }
    | PrimaryExpression '[' PrimaryExpression ']'{
        $$ = createBinaryNode(NODE_ARRAY_ACCESS, $1, $3);
    }
    | PrimaryExpression '.' LENGTH{
        $$ = createUnaryNode(NODE_LENGTH, $1);
    }
    | PrimaryExpression{
        $$ = $1;
    }
    | PrimaryExpression '.' IDENTIFIER '(' OptionalExpressionList ')'{
        $$ = createMethodCallNode($1, $3, $5);
    }
    | IDENTIFIER '(' OptionalExpressionList ')'{
        int argCount = getListLength($3);
        MacroDefinition *m = findMacro($1, 1, argCount);
        if(m != NULL){
            $$ = substituteNode(m->body, m->parameters, $3);
        }
        else{
            yyerror("Undefined expression macro");
        }
    };

PrimaryExpression:
    INTEGER_LITERAL{
        $$ = createIntegerNode($1);
    }
    | TRUE{
        $$ = createBooleanNode(NODE_TRUE);
    }
    | FALSE{
        $$ = createBooleanNode(NODE_FALSE);
    }
    | IDENTIFIER{
        $$ = createIdentifierNode($1);
    }
    | THIS{
        $$ = createSimpleNode(NODE_THIS);
    }
    | NEW INT '[' Expression ']'{
        $$ = createUnaryNode(NODE_NEW_ARRAY, $4);
    }
    | NEW IDENTIFIER '(' ')'{
        struct ASTNode *classNode = createIdentifierNode($2);
        $$ = createUnaryNode(NODE_NEW_OBJECT, classNode);
    }
    | '!' Expression{
        $$ = createUnaryNode(NODE_NOT, $2);
    }
    | '(' Expression ')'{
        $$ = createUnaryNode(NODE_PAREN, $2);
    };

MacroDefinition :
    MacroDefExpression{
        $$ = $1;
    }
    | MacroDefStatement{
        $$ = $1;
    };

MacroDefStatement :
    DEFINE_STMT IDENTIFIER '(' IDENTIFIER ',' IDENTIFIER ',' IDENTIFIER MacroIdentifierRestList ')' '{' StatementList '}'{
        struct ASTList *params = createParameterList($4, $6, $8, $9);
        struct ASTNode *body = createBlockNode($12);
        addMacro($2, params, body, 0);
        $$ = NULL;
    }
    | DEFINE_STMT0 IDENTIFIER '(' ')' '{' StatementList '}'{
        struct ASTNode *body = createBlockNode($6);
        addMacro($2, NULL, body, 0);
        $$ = NULL;
    }
    | DEFINE_STMT1 IDENTIFIER '(' IDENTIFIER ')' '{' StatementList '}'{
        struct ASTList *params = createParameterList($4, NULL, NULL, NULL);
        struct ASTNode *body = createBlockNode($7);
        addMacro($2, params, body, 0);
        $$ = NULL;
    }
    | DEFINE_STMT2 IDENTIFIER '(' IDENTIFIER ',' IDENTIFIER ')' '{' StatementList '}'{
        struct ASTList *params = createParameterList($4, $6, NULL, NULL);
        struct ASTNode *body = createBlockNode($9);
        addMacro($2, params, body, 0);
        $$ = NULL;
    };

MacroDefExpression :
    DEFINE_EXPR IDENTIFIER '(' IDENTIFIER ',' IDENTIFIER ',' IDENTIFIER MacroIdentifierRestList ')' '(' Expression ')'{
        struct ASTList *params = createParameterList($4, $6, $8, $9);
        addMacro($2, params, $12, 1);
        $$ = NULL;
    }
    | DEFINE_EXPR0 IDENTIFIER '(' ')' '(' Expression ')'{
        addMacro($2, NULL, $6, 1);
        $$ = NULL;
    }
    | DEFINE_EXPR1 IDENTIFIER '(' IDENTIFIER ')' '(' Expression ')'{
        struct ASTList *params = createParameterList($4, NULL, NULL, NULL);
        addMacro($2, params, $7, 1);
        $$ = NULL;
    }
    | DEFINE_EXPR2 IDENTIFIER '(' IDENTIFIER ',' IDENTIFIER ')' '(' Expression ')'{
        struct ASTList *params = createParameterList($4, $6, NULL, NULL);
        addMacro($2, params, $9, 1);
        $$ = NULL;
    };

MacroIdentifierRestList :
    {
        $$ = NULL;
    }
    | MacroIdentifierRestList ',' IDENTIFIER {
        if($1 == NULL){
            $$ = createListNode(createIdentifierNode($3));
        }
        else{
            appendList($1, createIdentifierNode($3));
            $$ = $1;
        }
    };
%%
void yyerror(const char *s){
    printf("//Failed to parse input code\n");
    exit(0);
}
int main(){
    return yyparse();
}