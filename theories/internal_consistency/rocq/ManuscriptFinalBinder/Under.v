(** Invoke the original recursive clause below the actual binder. *)
From Stdlib Require Import List.
From ManuscriptFinalBinder Require Extension Prefix Write.
From ManuscriptFinalChildStrong Require Ports Read.
From ManuscriptFinalWalk Require Main.
From ManuscriptWholePair Require Walk Schema Request.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticTyping Require TypingProgram GradeInduction.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticFactTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation t:=Schema.trace.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation rule:=ManuscriptFinalBinder.Physical.rule.
Lemma aligned G e c v k a b q F j (world:Schema.world G e)(req:derives G(Request.inputs(t e)(e 1)c v))
 (site:Walk.site G e c v(rule k)a b)
 (domain:derives G(GradeInduction.typed(v 17)(v 18)(v 6)(v 7)(v 8)q(Extension.full k b)F j)):
 derives G(GradeInduction.typed(v 17)(v 18)(a 2)(v 7)(v 8)q(Extension.full k b)F j).
Proof.
 eapply(ArithmeticFactTransport.transport _ _ _ Rule [v 6;v 7;v 8;q;Extension.full k b;F;j] _).
 - repeat split;first[apply eq_reflexivity|exact(symmetry _ _ _(Write.decoded world req site))|exact tt].
 - exact domain.
Qed.
Section Binder.
Context {G e c v} {a b:env} (world:Schema.world G e)(req:derives G(Request.inputs(t e)(e 1)c v))
 (safe:Main.guard G e v).
Theorem product (site:Walk.site G e c v SubjectTags.product_case a b)
 (calls:Main.children G e SubjectTags.product_case a b) q F j Z
 (typed:derives G(GradeInduction.typed(v 17)(v 18)(v 6)(v 7)(v 8)q(b 9)F j))
 (use:Read.use G e v(b 8)(a 3)(ext(a 1)(a 4))(TypingProgram.sort(a 7))(Succ(a 2))
   (ext(v 7)(b 9))(ext(v 8)(a 8))(b 11)(b 12)Z):derives G Z.
Proof.
 pose(domain:=aligned _ _ _ _ true a b q F j world req site typed).
 destruct(Prefix.inner G e c v true a b world req site safe q F j domain)as [prefix account].
 exact(Ports.product_family G e c v a b(a 8)Z world req site safe calls prefix account use).
Qed.
Theorem abstraction (site:Walk.site G e c v SubjectTags.lambda_case a b)
 (calls:Main.children G e SubjectTags.lambda_case a b) q F j Z
 (typed:derives G(GradeInduction.typed(v 17)(v 18)(v 6)(v 7)(v 8)q(b 11)F j))
 (use:Read.use G e v(b 10)(a 3)(ext(a 1)(a 4))(a 5)(Succ(a 2))
   (ext(v 7)(b 11))(ext(v 8)(a 9))(b 13)(b 14)Z):derives G Z.
Proof.
 pose(domain:=aligned _ _ _ _ false a b q F j world req site typed).
 destruct(Prefix.inner G e c v false a b world req site safe q F j domain)as [prefix account].
 exact(Ports.lambda_body G e c v a b(a 9)Z world req site safe calls prefix account use).
Qed.
End Binder.
Print Assumptions product.
Print Assumptions abstraction.
