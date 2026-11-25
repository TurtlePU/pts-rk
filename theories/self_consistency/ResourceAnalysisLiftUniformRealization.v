(** A single literal residual program works for every renaming of an analysis.
    This strengthens standard coverage before composing zero-cutoff lifts:
    equality of residual evaluations alone would not identify their programs. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes
  ResourceAnalysisLiftConstructorRealization ResourceComparisonRealization
  ResourceSubstitutionTransform ResourceSubstitutionSplice.
Import ListNotations.
Module ResourceAnalysisLiftUniformRealization.
Import CommonCodes Core Structural
  ResourceTyping.ResourceTyping ResourceTypingAnalysis.ResourceTypingAnalysis
  ResourceAnalysisShift.ResourceAnalysisShift
  ResourceAnalysisLiftConstructorRealization.ResourceAnalysisLiftConstructorRealization.

Definition UniformAnalysis selected n (M:Term nat n) d G B e :=
 exists p, Typed ε p InternalComparisonFolds.InternalComparisonFolds.expression /\
 app InternalComparisonFolds.InternalComparisonFolds.evaluate p =ᵝ
   GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.eval e) /\
 forall m rho (f:Fin n->Fin m),
 (forall i,fin_number(f i)=rho(fin_number i)) -> forall k,
 exists h,Typed ε h(AnalysisAt selected k(encode_term(rename f M))
   (ResourceSourceLiftRealization.ResourceSourceLiftRealization.shifted_code k(rename f M))
   d(map_context rho G)(shift_context k(map_context rho G))B p).
Definition UniformArguments selected n (u:Term nat n) As ds G e :=
 exists p, Typed ε p InternalComparisonFolds.InternalComparisonFolds.expression /\
 app InternalComparisonFolds.InternalComparisonFolds.evaluate p =ᵝ
   GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.eval e) /\
 forall m rho (f:Fin n->Fin m),
 (forall i,fin_number(f i)=rho(fin_number i)) -> forall k,
 exists h,Typed ε h(ArgumentsAt selected k(encode_term(rename f u))
   (ResourceSourceLiftRealization.ResourceSourceLiftRealization.shifted_code k(rename f u))
   As ds(map_context rho G)(shift_context k(map_context rho G))p).

Theorem uniform_analysis_realization selected :
 (forall n M d G B e,Analysis selected n M d G B e ->
   UniformAnalysis selected n M d G B e) /\
 (forall n u As ds G e,ArgumentAnalysis selected n u As ds G e ->
   UniformArguments selected n u As ds G e).
Proof.
 apply analysis_mutind.
 - intros n r.
   exists(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Leaf
     (ResourceComparisonRealization.ResourceComparisonRealization.result(encode_nat r)(encode_nat selected))).
   split;[apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.leaf_typed,
     ResourceComparisonRealization.ResourceComparisonRealization.result_typed|].
   split;[apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.leaf_evaluation,
     ResourceComparisonRealization.ResourceComparisonRealization.result_beta|].
   intros m rho f Hf k.
   exists(constant_witness selected k r
     (ResourceComparisonRealization.ResourceComparisonRealization.zip(encode_nat r)(encode_nat selected))
     (ResourceComparisonRealization.ResourceComparisonRealization.result(encode_nat r)(encode_nat selected))
     (ResourceComparisonRealization.ResourceComparisonRealization.witness(encode_nat r)(encode_nat selected))).
   apply constant_witness_typed;auto using
     ResourceComparisonRealization.ResourceComparisonRealization.zip_typed,
     ResourceComparisonRealization.ResourceComparisonRealization.result_typed,
     ResourceComparisonRealization.ResourceComparisonRealization.witness_typed.
 - intros n i A.
   exists(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Leaf
     (app(ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.checker true)
       (BranchingCarrier.BranchingCarrier.quote A))).
   split;[apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.leaf_typed;
     eapply arrow_application;[apply ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.checker_typed|
       apply BranchingCarrier.BranchingCarrier.quote_typed]|].
   split;[rewrite(proj1(ResourceTypingExpression.ResourceTypingExpression.types_expression_exact A));
     apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.leaf_evaluation,
       ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.checker_quote_beta|].
   intros m rho f Hf k;exists(variable_witness selected k(fin_number(f i))A).
   cbn[rename map_context map fst snd];rewrite <-Hf;apply variable_witness_typed.
 - intros n G ann body d B e HA [p[Hp[He IH]]].
   exists p;split;[exact Hp|];split;[exact He|].
   intros m rho f Hf k.
   destruct(IH(S m)(CodeSubstitution.lift_renaming rho)(weak f)(weak_numbers _ _ _ _ Hf)(S k))as[h Hh].
   exists(lambda_witness selected k m(rename f ann)(rename(weak f)body)d
     (map_context(CodeSubstitution.lift_renaming rho)G)B p h).
   pose proof(lambda_witness_typed selected k m(rename f ann)(rename(weak f)body)d
     (map_context(CodeSubstitution.lift_renaming rho)G)B p h Hp Hh)as H.
   rewrite bound_lift,outer_lift in H;exact H.
 - intros n G D f u df ds As B e es HA [p[Hp[He IH]]] HB [q[Hq[Hs IK]]].
   exists(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both p q).
   split;[now apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.both_typed|].
   split;[now apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.both_evaluation|].
   intros m rho xi Hxi k;destruct(IH m rho xi Hxi k)as[h Hh];destruct(IK m rho xi Hxi k)as[j Hj].
   exists(application_witness selected k m(rename xi f)(rename xi u)df ds
     (map_context rho G)As B p(map_context rho D)q h j).
   rewrite map_context_app;now apply application_witness_typed.
 - intros n u.
   exists(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Leaf
     (GuardedTables.GuardedTables.point true)).
   split;[apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.leaf_typed,
     GuardedTables.GuardedTables.point_typed|].
   split;[apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.leaf_evaluation;reflexivity|].
   intros m rho f Hf k;exists(nil_witness selected k m(rename f u));apply nil_witness_typed.
 - intros n G D u A As d ds T e es HA [p[Hp[He IH]]] HB [q[Hq[Hs IK]]].
   exists(ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both
     (ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Both p
       (ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.Leaf
         (ResourceComparisonRealization.ResourceComparisonRealization.result T A)))q).
   split;[apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.both_typed;
     [apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.both_typed;
       [exact Hp|apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.leaf_typed,
         ResourceComparisonRealization.ResourceComparisonRealization.result_typed]|exact Hq]|].
   split;[apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.both_evaluation;
     [apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.both_evaluation;
       [exact He|apply ResourceAnalysisConstructorRealization.ResourceAnalysisConstructorRealization.leaf_evaluation,
         ResourceComparisonRealization.ResourceComparisonRealization.result_beta]|exact Hs]|].
   intros m rho f Hf k;destruct(IH m rho f Hf k)as[h Hh];destruct(IK m rho f Hf k)as[j Hj].
   exists(cons_witness selected k m(rename f u)A As d ds(map_context rho G)T p
     (map_context rho D)q(ResourceComparisonRealization.ResourceComparisonRealization.zip T A)
     (ResourceComparisonRealization.ResourceComparisonRealization.result T A)h j
     (ResourceComparisonRealization.ResourceComparisonRealization.witness T A)).
   rewrite map_context_app;apply cons_witness_typed;auto using
     ResourceComparisonRealization.ResourceComparisonRealization.zip_typed,
     ResourceComparisonRealization.ResourceComparisonRealization.result_typed,
     ResourceComparisonRealization.ResourceComparisonRealization.witness_typed.
Qed.

Fixpoint lift_renaming (k:nat) {n} : Fin n -> Fin(k+n) :=
 match k with 0=>fun i=>i |S j=>fun i=>fsucc(lift_renaming j i)end.
Lemma lift_renaming_numbers k n(i:Fin n) :
 fin_number(lift_renaming k i)=k+fin_number i.
Proof. induction k;cbn[lift_renaming fin_number Nat.add];congruence. Qed.
Lemma lift_term_renamed k n(u:Term nat n) :
 rename(lift_renaming k)u=ResourceSubstitutionTransform.ResourceSubstitutionTransform.lift_term k u.
Proof.
 induction k;[apply rename_id|].
 cbn[ResourceSubstitutionTransform.ResourceSubstitutionTransform.lift_term].
 rewrite <-IHk;unfold shift;rewrite rename_comp;reflexivity.
Qed.
Lemma lift_context_mapped k G :
 map_context(fun i=>k+i)G=ResourceSubstitutionSplice.ResourceSubstitutionSplice.lift_context k G.
Proof. reflexivity. Qed.

Theorem iterated_step_realization selected n(u:Term nat n)q D A e :
 Analysis selected n u q D A e ->
 exists p,Typed ε p InternalComparisonFolds.InternalComparisonFolds.expression /\
 app InternalComparisonFolds.InternalComparisonFolds.evaluate p =ᵝ
   GuardedTables.GuardedTables.point(CheckerComparisons.CheckerComparisons.eval e) /\
 forall k,exists h,Typed ε h(AnalysisAt selected 0
   (encode_term(ResourceSubstitutionTransform.ResourceSubstitutionTransform.lift_term k u))
   (encode_term(ResourceSubstitutionTransform.ResourceSubstitutionTransform.lift_term(S k)u))q
   (ResourceSubstitutionSplice.ResourceSubstitutionSplice.lift_context k D)
   (ResourceSubstitutionSplice.ResourceSubstitutionSplice.lift_context(S k)D)A p).
Proof.
 intro H;destruct(proj1(uniform_analysis_realization selected) _ _ _ _ _ _ H)as[p[Hp[He IH]]].
 exists p;split;[exact Hp|];split;[exact He|];intro k.
 destruct(IH(k+n)(fun i=>k+i)(lift_renaming k)(lift_renaming_numbers k n)0)as[h Hh].
 exists h;rewrite lift_term_renamed,lift_context_mapped in Hh.
 pose proof(ResourceSourceLiftRealization.ResourceSourceLiftRealization.shifted_code_exact
   0 (k+n)(ResourceSubstitutionTransform.ResourceSubstitutionTransform.lift_term k u))as E.
 change(ResourceSourceLiftRealization.ResourceSourceLiftRealization.shifted_code 0
   (ResourceSubstitutionTransform.ResourceSubstitutionTransform.lift_term k u)=
   encode_term(ResourceSubstitutionTransform.ResourceSubstitutionTransform.lift_term(S k)u))in E.
 rewrite <-E.
 rewrite ResourceSubstitutionSplice.ResourceSubstitutionSplice.lift_context_succ.
 exact Hh.
Qed.
End ResourceAnalysisLiftUniformRealization.
Print Assumptions ResourceAnalysisLiftUniformRealization.uniform_analysis_realization.
Print Assumptions ResourceAnalysisLiftUniformRealization.iterated_step_realization.
