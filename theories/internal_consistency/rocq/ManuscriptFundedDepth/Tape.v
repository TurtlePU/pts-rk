(** Bounded induction reads the existing tape without a bound on its length in
    the old model. Its old depth at the last digit will give that bound. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedDepth Require Import DepthRows Edges.
From ManuscriptCutTip Require TipState.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppBase CutAppDescent.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From PTSrk.SelfConsistency Require Import ArithmeticPrefixRules ArithmeticBoundedDigits ArithmeticFiniteChoiceConstruction
 ArithmeticInductionSyntax ArithmeticCallBounds ArithmeticModelCarrier ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation st:=subst_term.
Definition point cut (e:env) T len n m u:=Imp(Le(Var 0)(shift_term len))
 (state cut (mapped shift_term e)(shift_term T)(Var 0)(shift_term n)(shift_term m)(shift_term u)).
Lemma state_ext cut e g T i n m u (h:forall j,e j=g j):state cut e T i n m u=state cut g T i n m u.
Proof. unfold state,locals;rewrite h;f_equal;apply call_ext;intro j;unfold mapped;rewrite h;reflexivity. Qed.
Lemma point_at cut e T len n m u i:inst i(point cut e T len n m u)=Imp(Le i len)(state cut e T i n m u).
Proof. unfold point,inst;cbn[subst_formula];rewrite state_sub,!ArithmeticEquality.instantiate_shift_term;f_equal;apply state_ext;intro;apply ArithmeticEquality.instantiate_shift_term. Qed.
Theorem run G cut e T len n m u (bank:derives G(funds e))
 (lines:derives G(rows(CutSpine.edge_code cut)T(CutSpine.word e)len e))(root:derives G(state cut e T Zero n m u)):
 derives G(state cut e T len n m u).
Proof.
 assert(all:derives G(All(point cut e T len n m u))).
 { apply induct.
   - apply bounded_imp;[constructor|apply DepthRows.small].
   - rewrite point_at;apply imp_intro,under,root.
   - apply all_intro,imp_intro,imp_intro.
     unfold point at 1;cbn [subst_formula];rewrite state_sub,!ArithmeticOrderDeductions.next_shift.
     rewrite(state_ext cut (mapped(st next_subst)(mapped shift_term e))(mapped shift_term e))by(intro;apply ArithmeticOrderDeductions.next_shift).
     pose proof(renaming _ _ S bank)as b;rewrite funds_ren in b.
     pose proof(renaming _ _ S lines)as l;rewrite rows_ren in l.
     match goal with |-derives ?J _=>assert(h:derives J(Le(Succ(Var 0))(shift_term len)))
       by(eapply ArithmeticFiniteChoiceConstruction.same_formula;[apply here|cbn[subst_formula subst_term next_subst];rewrite ?ArithmeticOrderDeductions.next_shift;reflexivity])end.
     eapply(Edges.line _ cut (mapped shift_term e)(shift_term T)(Var 0)).
     + do 2 apply under;exact b.
     + eapply imp_elim;[apply under,here|apply ArithmeticCallBounds.forget_successor,h].
     + pose(q:=ArithmeticPrefixRules.use_row _ _ _ _ ltac:(do 2 apply under;exact l) h).
       rewrite RoundPath.at_index in q;exact q. }
 pose proof(all_elim _ _ len all)as out;rewrite point_at in out;exact(imp_elim _ _ _ out(reflexive _ _)).
Qed.

Theorem decoded G cut e T len (base tip:env) n m u (bank:derives G(funds e))
 (base_fit:derives G(Le(CutSpine.tip base)(CutSpine.word e)))
 (start:derives G(nums cut e base n m u))(walk:derives G(CutSpine.path cut e T(CutSpine.tip base)len(CutSpine.tip tip))):
 derives G(nums cut e tip(Add n len)(Add m len)u).
Proof.
 pose(path:=and_right _ _ _(and_left _ _ _ walk)).
 pose(digit0:=and_left _ _ _ path);pose(values:=and_right _ _ _ path).
 pose(bfit:=transitive _ _ _ _ base_fit(and_right _ _ _ bank)).
 apply(DepthRows.read G cut e tip T len n m u);[|exact(and_right _ _ _ values)].
 apply(run _ _ _ _ _ _ _ _ bank(and_left _ _ _ values)).
 apply(DepthRows.put _ _ _ base _ _ _ _ _ bfit digit0).
 apply and_intro;[eapply two_equal;[apply eq_reflexivity|apply ArithmeticEquality.symmetry,arithmetic,addition_zero|exact(and_left _ _ _ start)]|].
 apply and_intro;[eapply two_equal;[apply eq_reflexivity|apply ArithmeticEquality.symmetry,arithmetic,addition_zero|exact(and_left _ _ _(and_right _ _ _ start))]|exact(and_right _ _ _(and_right _ _ _ start))].
Qed.
Print Assumptions decoded.
