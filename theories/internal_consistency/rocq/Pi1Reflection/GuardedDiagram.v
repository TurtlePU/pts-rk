(** The actual bounded first-order body supplies an admissible motive, with
    arbitrary model parameters. Residual motives in a PTS typing derivation
    need not have this syntax. *)
From PTSrk Require Import -(notations) Syntax.
From Hw Require Import Theories EARelationalSemantics EARelationalModelLaws HSetSemantics EANativeInduction.
From Pi1Reflection Require DiagramMatrix Guard.
From CutTransfer Require Prefix.
From Hw Require FullNATInterpretation.
Import DiagramMatrix.
Unset Implicit Arguments.

Fixpoint truth M {n} (v:Fin n->H.term) (rho:er_valuation M) (p:F.formula n) : Prop :=
 match p with
 | F.equal a b=>er_formula_denote M rho(H.Eq(tm v a)(tm v b))
 | F.less_equal a b=>er_formula_denote M rho(le(tm v a)(tm v b))
 | F.falsity=>False | F.implication a b=>truth M v rho a->truth M v rho b
 | F.conjunction a b=>truth M v rho a /\ truth M v rho b
 | F.disjunction a b=>truth M v rho a \/ truth M v rho b
 | F.universal a=>forall x,truth M (lift v)(er_extend M x rho)a
 | F.existential a=>exists x,truth M (lift v)(er_extend M x rho)a
 end.
Lemma faithful M (classic:h_classical)(HM:er_model M) n p (bounded:@bounded_fo n p):
 forall v rho,er_formula_denote M rho(fm v p)<->truth M v rho p.
Proof.
 pose(A:=er_model_algebra M HM);induction bounded;intros v rho;cbn [fm truth].
 - reflexivity.
 - reflexivity.
 - split;[intro impossible;apply impossible|contradiction].
   destruct(er_zero_total M A)as [z hz].
   apply(proj2(er_eq_values M A rho zero zero z z hz hz)),er_eq_refl,A.
 - cbn [er_formula_denote];now rewrite IHbounded1,IHbounded2.
 - rewrite er_and_denote by exact classic;now rewrite IHbounded1,IHbounded2.
 - cbn [er_formula_denote]. split;intros all x h;apply IHbounded,all;exact h.
 - cbn [er_formula_denote]. split.
   + intros no;apply classic;intro absent;apply no;intros x in_range h.
     apply absent;exists x;split;[exact in_range|now apply IHbounded].
   + intros [x [h q]] reject;apply(reject x h);now apply IHbounded.
Qed.

Definition instance M v rho phi margin stage (x:er_carrier M) :=
 truth M v (er_extend M x rho)(body(Prefix.stage stage)(FullNATInterpretation.full_nat_translation margin phi)).
Theorem admissible M (classic:h_classical)(HM:er_model M) v rho phi margin stage
 (env:forall i,term_wf TEA(v i)=true):
 ean_bounded_definable M(instance M v rho phi margin stage).
Proof.
 exists(fm v(body(Prefix.stage stage)(FullNATInterpretation.full_nat_translation margin phi))),rho.
 split;[apply delta_matrix,env|]. intro x;apply faithful;[exact classic|exact HM|apply body_bound].
Qed.

(** Induction on this particular motive works even at a nonstandard code. *)
Corollary diagram_induction M (classic:h_classical)(HM:er_model M) v rho phi margin stage
 (env:forall i,term_wf TEA(v i)=true):
 let P:=instance M v rho phi margin stage in
 (forall z, er_zero M z->P z)->(forall x y,er_successor M x y->P x->P y)->forall x,P x.
Proof. cbn zeta;apply(ean_definable_induction M classic HM),admissible;assumption. Qed.
Print Assumptions faithful.
Print Assumptions admissible.
Print Assumptions diagram_induction.
