%{
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef struct ASTNode ASTNode;
typedef struct ASTList ASTList;
#include "A1.tab.h" 
%}
%option noyywrap
%option yylineno
%%
[ \t\n\r]+                     { /* ignore */ }
"//".*                         { /* single-line comments */ }
"/*"([^*]|\*+[^/*])*\*+"/"    { /* multi-line comments */ }

"#defineExpr0"                 { return DEFINE_EXPR0; }
"#defineExpr1"                 { return DEFINE_EXPR1; }
"#defineExpr2"                 { return DEFINE_EXPR2; }
"#defineExpr"                  { return DEFINE_EXPR; }

"#defineStmt0"                 { return DEFINE_STMT0; }
"#defineStmt1"                 { return DEFINE_STMT1; }
"#defineStmt2"                 { return DEFINE_STMT2; }
"#defineStmt"                  { return DEFINE_STMT; }

"class"                        { return CLASS; }
"public"                       { return PUBLIC; }
"static"                       { return STATIC; }
"void"                         { return VOID; }
"main"                         { return MAIN; }
"String"                       { return STRING; }
"System.out.println"           { return SYS_OUT; }
"extends"                      { return EXTENDS; }
"return"                       { return RETURN; }
"int"                          { return INT; }
"boolean"                      { return BOOL; }
"if"                           { return IF; }
"else"                         { return ELSE; }
"while"                        { return WHILE; }
"length"                       { return LENGTH; }
"true"                         { return TRUE; }
"false"                        { return FALSE; }
"this"                         { return THIS; }
"new"                          { return NEW; }

"&&"                           { return AND; }
"||"                           { return OR; }
"!="                           { return NEQ; }
"<="                           { return LEQ; }

[0-9]+                         {
                                 yylval.number = atoi(yytext);
                                 return INTEGER_LITERAL;
                               }
[a-zA-Z_][a-zA-Z0-9_]*         {
                                 yylval.string = strdup(yytext);
                                 return IDENTIFIER;
                               }
"{"|"}"|"("|")"|"["|"]"|";"|","|"="|"+"|"-"|"*"|"/"|"!"|"." {
                                 return yytext[0];
                               }
.                              {
                                 fprintf(stderr, "Lexical error: Unexpected character '%s' at line %d\n", yytext, yylineno);
                               }

%%