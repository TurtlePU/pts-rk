(** Instantiation of bounded EA formulas with a finite list of local fields
    followed by the unchanged parameter environment. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticDomainSyntax ArithmeticFormulaSubstitution ArithmeticFormulaActions
 ArithmeticSubstitutionComposition ArithmeticSourceModelWitnesses ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticClauseFormula
 ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticClauseAssignments ArithmeticFiniteSetActions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition env := nat -> term.
Definition mapped (f:term->term)(e:env) : env := fun i=>f(e i).
Fixpoint fields (xs:list term)(e:env) i := match xs,i with
 | [],_=>e i | x::_,0=>x | _::xs,S j=>fields xs e j end.
Definition call A xs e:=subst_formula (fields xs e) A.
Lemma fields_map f xs e i : f(fields xs e i)=fields(map f xs)(mapped f e)i.
Proof. revert i;induction xs;intros [|i];cbn;auto. Qed.
Lemma fields_app xs ys e i :fields(xs++ys)e i=fields xs(fields ys e)i.
Proof. revert i;induction xs;intros [|i];cbn;auto. Qed.
Lemma call_ren A xs e f:rename_formula f(call A xs e)=call A (map(rename_term f)xs)(mapped(rename_term f)e).
Proof. unfold call;rewrite ArithmeticFormulaActions.rename_subst_formula;apply ArithmeticFormulaSubstitution.subst_formula_ext,fields_map. Qed.
Lemma call_sub A xs e f:subst_formula f(call A xs e)=call A (map(subst_term f)xs)(mapped(subst_term f)e).
Proof. unfold call;rewrite ArithmeticSubstitutionComposition.formula_comp;apply ArithmeticFormulaSubstitution.subst_formula_ext,fields_map. Qed.
Lemma call_bounded A xs e (H:bounded A):bounded(call A xs e).
Proof. apply ArithmeticFiniteSetActions.substitution_bounded,H. Qed.
Lemma call_ext A xs e g (E:forall i,e i=g i):call A xs e=call A xs g.
Proof. unfold call;apply ArithmeticFormulaSubstitution.subst_formula_ext;intro i;revert i;induction xs as [|x xs IH];intros [|i];cbn;auto. Qed.
Definition front k (a:env):= map a (seq 0 k).
Local Abbreviation up:=ArithmeticClauseFormula.up.
Definition locals k b A xs e:=ArithmeticBoundedQuantifierBlocks.exists_block k b
 (call A (front k Var++map(up k)xs)(mapped(up k)e)).
Lemma locals_sub k b A xs e f:subst_formula f(locals k b A xs e)=
 locals k (subst_term f b) A (map(subst_term f)xs)(mapped(subst_term f)e).
Proof.
 unfold locals;rewrite ArithmeticGroundHornSyntax.block_subst,call_sub,map_app.
 unfold front;rewrite !map_map.
 rewrite (map_ext_in (fun i=>subst_term (ArithmeticGroundHornSyntax.lifts k f)(Var i)) Var) by
 (intros i h;apply ArithmeticGroundHornSyntax.lifts_before;apply in_seq in h;lia).
 rewrite (map_ext (fun t=>subst_term (ArithmeticGroundHornSyntax.lifts k f)(up k t))
 (fun t=>up k(subst_term f t))) by apply ArithmeticGroundHornSyntax.lifted_up.
 f_equal;apply call_ext;intro;apply ArithmeticGroundHornSyntax.lifted_up.
Qed.
Lemma locals_ren k b A xs e f:rename_formula f(locals k b A xs e)=
 locals k (rename_term f b) A (map(rename_term f)xs)(mapped(rename_term f)e).
Proof.
 rewrite <-ArithmeticDomainSyntax.variables_substitution,locals_sub,ArithmeticSubstitutionComposition.term_variables.
 rewrite (map_ext (subst_term(fun i=>Var(f i)))(rename_term f)) by (intro;apply ArithmeticSubstitutionComposition.term_variables).
 unfold locals;f_equal;apply call_ext;intro;unfold mapped;rewrite ArithmeticSubstitutionComposition.term_variables;reflexivity.
Qed.
Lemma locals_bounded k b A xs e (H:bounded A):bounded(locals k b A xs e).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded,call_bounded,H. Qed.
Lemma introduce G k b A xs e a (bounds:forall i,i<k->derives G(Le(a i)b))
 (body:derives G(call A(front k a++xs)e)):derives G(locals k b A xs e).
Proof.
 apply(ArithmeticWitnessAssignments.witnesses _ _ _ _ a bounds);rewrite call_sub,map_app.
 unfold front;rewrite !map_map.
 rewrite (map_ext_in (fun i=>subst_term(ArithmeticLocalAssignments.assign k a)(Var i)) a)
 by (intros i h;apply ArithmeticLocalAssignments.assign_before;apply in_seq in h;lia).
 rewrite (map_ext (fun t=>subst_term(ArithmeticLocalAssignments.assign k a)(up k t)) id)
 by (intro;apply ArithmeticLocalAssignments.assign_up).
 rewrite map_id. rewrite (call_ext _ _ _ e) by (intro;apply ArithmeticLocalAssignments.assign_up);exact body.
Qed.
Definition eliminate G k b A xs e Z (H:derives G(locals k b A xs e))
 (go:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall a,
 (forall i,i<k->derives J(Le(a i)(rename_term f b)))->
 derives J(call A(front k a++map(rename_term f)xs)(mapped(rename_term f)e))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H].
 eapply(go _ _ (ArithmeticSourceModelWitnesses.under_block k G b _) Var);
 [intros;apply under,ArithmeticClauseAssignments.variable_bound;assumption|apply here].
Qed.
