(** Uniform functionality of the six-rule table's erasure graph, and the
    variable and universe endpoints needed by the fresh-variable observation. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticStrongInduction ArithmeticInductionSyntax
 ArithmeticFactTransport ArithmeticTreeDeductions ArithmeticCallBounds ArithmeticFormulaActions ArithmeticArgumentPruning ArithmeticCallSyntax.
From ManuscriptArithmeticTerminal Require FreshTest.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionRows ErasureFunctionCompare.
From ManuscriptArithmeticTyping Require Export ErasureFunctionViews.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Lemma step G W V R H n m t x y (M:derives G(TypingProgram.model V R (Succ W) H))
 (O:derives G(ArithmeticCheckerFacts.model W R (Succ W))) (I:derives G(prior V H t))
 (P:derives G(erases V H n t x)) (Q:derives G(erases V H m t y)) : derives G(Eq x y).
Proof.
 eapply (inspect_code _ _ _ _ _ _ _ _ _ M P).
 intros J f s a mv _ T X A.
 pose proof (mv _ M) as joint;rewrite model_ren in joint.
 pose proof (mv _ O) as original;rewrite ArithmeticCheckerFacts.model_rename in original.
 pose proof (mv _ I) as prior0;rewrite prior_ren in prior0.
 pose proof (mv _ Q) as second;rewrite erases_ren in second.
 pose proof (transport_input _ _ _ _ _ _ _ _ (eq_reflexivity _ _) (symmetry _ _ _ T) second) as at_shape.
 cbn [rename_formula].
 eapply (inspect_shape _ _ _ _ _ _ _ _ _ _ joint at_shape).
 intros K g b move _ same Y B;cbn [rename_formula].
 pose proof (move _ original) as orig;rewrite ArithmeticCheckerFacts.model_rename in orig.
 pose proof (move _ prior0) as past0;rewrite prior_ren in past0.
 pose proof (move _ T) as E;cbn [rename_formula] in E;rewrite full_ren in E.
 pose proof (move _ X) as U;cbn [rename_formula] in U;rewrite raw_ren in U.
 eapply transitivity;[apply symmetry;exact U|]. eapply transitivity;[|exact Y].
 eapply compare;[exact orig|exact past0|exact E|apply symmetry;exact same|exact (move_sites _ _ _ _ _ _ _ _ _ move A)|exact B].
Qed.
Lemma advance G W V R H t (M:derives G(TypingProgram.model V R (Succ W) H))
 (O:derives G(ArithmeticCheckerFacts.model W R (Succ W))) (I:derives G(prior V H t)) : derives G(row V H t).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 4 V _ _ M) as m;unfold ArithmeticQuantifierBlocks.raise in m;rewrite model_ren in m.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 4 V _ _ O) as o;unfold ArithmeticQuantifierBlocks.raise in o;rewrite ArithmeticCheckerFacts.model_rename in o.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 4 V _ _ I) as d;unfold ArithmeticQuantifierBlocks.raise in d;rewrite prior_ren in d.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 2 apply imp_intro.
 eapply step;[do 2 apply under;exact m|do 2 apply under;exact o|do 2 apply under;exact d|apply under,here|apply here].
Qed.
Theorem all_terms G W V R H (M:derives G(TypingProgram.model V R (Succ W) H))
 (O:derives G(ArithmeticCheckerFacts.model W R (Succ W))) : derives G(All (property V H)).
Proof.
 apply ArithmeticStrongInduction.course_of_values;[apply small|].
 pose proof (renaming _ _ Datatypes.S M) as m;rewrite model_ren in m.
 pose proof (renaming _ _ Datatypes.S O) as o;rewrite ArithmeticCheckerFacts.model_rename in o.
 apply all_intro,imp_intro;eapply advance;[apply under;exact m|apply under;exact o|].
 unfold ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite prop_ren;apply here.
Qed.
Theorem unique G W V R H n m t x y (M:derives G(TypingProgram.model V R (Succ W) H))
 (O:derives G(ArithmeticCheckerFacts.model W R (Succ W)))
 (P:derives G(erases V H n t x)) (Q:derives G(erases V H m t y)) : derives G(Eq x y).
Proof. pose proof (all_elim _ _ t (all_terms _ _ _ _ _ M O)) as A;rewrite at_term in A;eapply read;eassumption. Qed.
Theorem variable G V R m H n i u (M:derives G(TypingProgram.model V R m H))
 (P:derives G(erases V H n (var i) u)) : derives G(Eq u (var i)).
Proof.
 eapply (inspect_shape _ _ _ _ _ _ evar (fun _=>i) _ _ M P).
 intros J f b mv N T U B;cbn [rename_formula].
 eapply transitivity;[apply symmetry;exact U|exact T].
Qed.
Theorem var0 G V R m H n u (M:derives G(TypingProgram.model V R m H))
 (P:derives G(erases V H n FreshTest.var0 u)) : derives G(Eq u FreshTest.var0).
Proof. exact (variable _ _ _ _ _ _ _ _ M P). Qed.
(** The rank and the actual marker field come from the two original Natural
    rows. Neither field is required to be a standard numeral. *)
Theorem sort_marker G V R m H n l u Z (M:derives G(TypingProgram.model V R m H))
 (P:derives G(erases V H n (sort l) u))
 (use:forall J f i h, moves G J f ->
   derives J(fact (rn f R) (rn f m) Natural [rn f l;i]) ->
   derives J(fact (rn f R) (rn f m) Natural [h;plus3 i]) ->
   derives J(Eq (rn f u) (FreshTest.sort_input h)) -> derives J(rename_formula f Z)) : derives G Z.
Proof.
 eapply (inspect_shape _ _ _ _ _ _ esort (fun _=>l) _ _ M P).
 intros J f b mv N T U [_ O];apply (use J f (b 2) (b 3) mv).
 - eapply (ArithmeticFactTransport.transport _ _ _ _ [b 1;b 2]);[|exact (O 0 _ _ eq_refl)].
   split;[exact (ArithmeticTreeDeductions.unary_injective _ _ _ _ T)|split;[apply eq_reflexivity|exact tt]].
 - exact (O 1 _ _ eq_refl).
 - apply symmetry;exact U.
Qed.
Theorem raw_variable G V R m H n t i (M:derives G(TypingProgram.model V R m H))
 (P:derives G(erases V H n t (var i))) : derives G(Eq t (var i)).
Proof.
 eapply (inspect_code _ _ _ _ _ _ _ _ _ M P).
 intros J f s a mv N T U A;cbn [rename_formula].
 unfold var in U;rewrite ArithmeticArgumentPruning.unary_rename in U.
 destruct s;try solve [apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact U];discriminate].
 eapply transitivity;[apply symmetry;exact T|exact U].
Qed.
Definition has_marker m u := BEx m (Eq (shift_term u) (FreshTest.sort_input (Var 0))).
Local Lemma marker_ren h f : rn f (FreshTest.sort_input h)=FreshTest.sort_input (rn f h).
Proof. exact (raw_ren esort (fun _=>h) f). Qed.
Lemma has_marker_ren m u f : rename_formula f (has_marker m u)=has_marker (rn f m) (rn f u).
Proof.
 unfold has_marker,BEx;cbn [rename_formula];rewrite !ArithmeticFormulaActions.rename_shift.
 rewrite marker_ren;reflexivity.
Qed.
Local Lemma marker_inst h : subst_term (replace_zero h) (FreshTest.sort_input (Var 0))=FreshTest.sort_input h.
Proof.
 change (subst_term (replace_zero h) (universe (Var 0))=universe h).
 unfold universe,TypingProgram.tuple,lam,ap,var,sort,dummy,binary,unary;
 repeat rewrite ArithmeticCallSyntax.pair_subst;reflexivity.
Qed.
Theorem marker_witness G V R m H n l u (M:derives G(TypingProgram.model V R m H))
 (P:derives G(erases V H n (sort l) u)) : derives G(has_marker m u).
Proof.
 eapply (sort_marker _ _ _ _ _ _ _ _ _ M P).
 intros J f i h mv L U E;rewrite has_marker_ren. unfold has_marker.
 eapply (ex_intro _ _ h);unfold inst;cbn [subst_formula];rewrite !instantiate_shift_term,marker_inst.
 apply and_intro;[apply ArithmeticCallBounds.forget_successor;exact (field_bound _ _ _ _ _ 0 U)|exact E].
Qed.
Print Assumptions all_terms.
Print Assumptions unique.
Print Assumptions variable.
Print Assumptions var0.
Print Assumptions raw_variable.
Print Assumptions sort_marker.
Print Assumptions marker_witness.
