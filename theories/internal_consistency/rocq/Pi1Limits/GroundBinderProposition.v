(** Combine decisions without calling a general-purpose proof search on the
    numerical instances. The four signed templates are fixed with the formula. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRFunctionalSyntax.
From Pi1Limits Require Import GroundBinderLiteral GroundBinderMatrix GroundOpenCode GroundProofArguments
 GroundProofSequent GroundDegreeShape.
Import ListNotations DirectRKernel.Core Structural Codes FirstOrder FunctionalSyntax.
Unset Implicit Arguments.

Definition connective {k} imp (p q:formula k):=if imp:bool then implication p q else conjunction p q.
Definition bit imp a b:=if imp:bool then implb a b else andb a b.
Lemma deduction {k} imp a b (p q:formula k):
 derives [signed a p;signed b q](signed(bit imp a b)(connective imp p q)).
Proof.
 destruct imp,a,b;unfold bit,connective,signed,negb,implb,andb,neg.
 all:try solve[apply implication_intro,hypothesis;cbn;tauto].
 - apply implication_intro;apply implication_elim with(A:=q);[apply hypothesis;cbn;tauto|].
   apply implication_elim with(A:=p);apply hypothesis;cbn;tauto.
 - apply implication_intro,source_ex_falso;apply implication_elim with(A:=p);apply hypothesis;cbn;tauto.
 - apply conjunction_intro;apply hypothesis;cbn;tauto.
 - apply implication_intro;apply implication_elim with(A:=q);[apply hypothesis;cbn;tauto|].
   apply conjunction_right with(A:=p),hypothesis;now left.
 - apply implication_intro;apply implication_elim with(A:=p);[apply hypothesis;cbn;tauto|].
   apply conjunction_left with(B:=q),hypothesis;now left.
 - apply implication_intro;apply implication_elim with(A:=p);[apply hypothesis;cbn;tauto|].
   apply conjunction_left with(B:=q),hypothesis;now left.
Qed.
Definition op {k} imp a b (p q:formula k):=operator _ _ _ (deduction imp a b p q).
Definition four (f:bool->bool->nat):=Nat.max(Nat.max(f true true)(f true false))(Nat.max(f false true)(f false false)).
Lemma below f a b:f a b<=four f.
Proof. unfold four;destruct a,b;lia. Qed.
Definition ceiling {k} imp (p q:formula k):=Nat.max constants(four(fun a b=>stamp(op imp a b p q))).
Definition term {k} imp a b (p q:formula k) v l r:=app(app(run(op imp a b p q)k v)l)r.
Theorem construct {k} imp a b (p q:formula k) v l r c
 (left:Typed ε l(translate_formula(signed a p)(digits v)) /\ stamp l<=c)
 (right:Typed ε r(translate_formula(signed b q)(digits v)) /\ stamp r<=c)
 (static:ceiling imp p q<=c):
 let t:=term imp a b p q v l r in
 Typed ε t(translate_formula(signed(bit imp a b)(connective imp p q))(digits v)) /\ stamp t<=c.
Proof.
 destruct left as[lt lc],right as[rt rc]. unfold ceiling in static.
 pose proof(operator_typed _ _ _ (deduction imp a b p q))as fn;fold(op imp a b p q)in fn.
 pose proof(run_typed _ _ _ ε _ v fn)as call.
 pose proof(below(fun a b=>stamp(op imp a b p q))a b)as z;cbv beta in z.
 unfold term;split;[eapply arrow_application;[eapply arrow_application;[exact call|exact lt]|exact rt]|].
 pose proof(run_stamp k(op imp a b p q)v c ltac:(lia) ltac:(lia)).
 cbn [stamp];lia.
Qed.
Print Assumptions construct.
