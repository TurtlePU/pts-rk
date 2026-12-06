(** Physical registers of the root deletion at a contracted lambda. *)
From Stdlib Require Import List.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition data n D E A i cb b hb B g q u hm s m T j:=
 nth j [n;D;E;A;i;cb;b;hb;B;g;q;u;hm;s;m;T] Zero.
Definition body (p a:env):=CertificateLabels.paired(p 18)(p 19)(p 0)(p 1)
 (Succ(a 0))(TypingProgram.extend(a 1)(a 3))(TypingProgram.extend(a 2)(a 4))
 (a 5)(a 6)(a 7)(a 8)(a 9).
Definition operand (p a:env):=CertificateLabels.paired(p 16)(p 17)(p 14)(p 15)
 (a 0)(a 1)(a 2)(a 10)(a 11)(a 12)(a 3)(a 4).
Definition cut (p:env) u b s:=fact(p 13)(Succ(p 12))Substitute[Zero;u;b;s].
Definition cuts p(a:env):=And(cut p(a 11)(a 6)(a 13))
 (And(cut p(a 12)(a 7)(a 14))(cut p(a 11)(a 8)(a 15))).
Definition coords(a:env)j:=nth j[a 5;Succ(a 0);TypingProgram.extend(a 1)(a 3);
 TypingProgram.extend(a 2)(a 4);a 6;a 8;a 9]Zero.
Definition request(p a:env)j:=nth j[Zero;a 0;Zero;a 1;a 2;a 11;a 12;a 3;a 4;
 a 10;a 7;a 13;a 14;a 15;p 20;p 20]Zero.
