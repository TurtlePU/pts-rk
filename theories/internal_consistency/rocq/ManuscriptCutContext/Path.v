(** Bounded induction on the original length, reading each existing edge. *)
From Stdlib Require Import List Lia.
From ManuscriptCutContext Require State Step.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppBase CutAppDescent.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From PTSrk.SelfConsistency Require Import ArithmeticPrefixRules ArithmeticBoundedDigits ArithmeticFiniteChoiceConstruction
 ArithmeticInductionSyntax ArithmeticCallBounds ArithmeticModelCarrier ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation st:=subst_term.
Definition point (e:env) R T length:=Imp(Le(Var 0)(shift_term length))(State.state(mapped shift_term e)(shift_term R)(shift_term T)(Var 0)).
Lemma state_ext e g R T i(h:forall j,e j=g j):State.state e R T i=State.state g R T i.
Proof. unfold State.state,locals;rewrite h;f_equal;apply call_ext;intro j;unfold mapped;now rewrite h. Qed.
Lemma point_at e R T len i:inst i(point e R T len)=Imp(Le i len)(State.state e R T i).
Proof. unfold point,inst;cbn[subst_formula];rewrite State.state_sub,!ArithmeticEquality.instantiate_shift_term;f_equal;apply state_ext;intro;apply ArithmeticEquality.instantiate_shift_term. Qed.
Theorem run G mode e R T len (bank:derives G(Step.bank mode e R))
 (lines:derives G(rows(CutSpine.edge_code mode)T(CutSpine.word e)len e))(root:derives G(State.state e R T Zero)):
 derives G(State.state e R T len).
Proof.
 assert(all:derives G(All(point e R T len))).
 { apply induct.
   - apply bounded_imp;[constructor|apply State.small].
   - rewrite point_at;apply imp_intro,under,root.
   - apply all_intro,imp_intro,imp_intro.
     unfold point at 1;cbn[subst_formula];rewrite State.state_sub,!ArithmeticOrderDeductions.next_shift.
     rewrite(state_ext (mapped(st next_subst)(mapped shift_term e))(mapped shift_term e))by(intro;apply ArithmeticOrderDeductions.next_shift).
     pose proof(renaming _ _ S bank)as b;rewrite Step.bank_ren in b.
     pose proof(renaming _ _ S lines)as l;rewrite rows_ren in l.

     match goal with |-derives ?J _=>assert(h:derives J(Le(Succ(Var 0))(shift_term len)))
       by(eapply ArithmeticFiniteChoiceConstruction.same_formula;[apply here|cbn[subst_formula subst_term next_subst];rewrite ?ArithmeticOrderDeductions.next_shift;reflexivity])end.
     eapply(Step.line _ mode (mapped shift_term e)(shift_term R)(shift_term T)(Var 0)).
     + do 2 apply under;exact b.
     + eapply imp_elim;[apply under,here|apply ArithmeticCallBounds.forget_successor,h].
     + pose(q:=ArithmeticPrefixRules.use_row _ _ _ _ ltac:(do 2 apply under;exact l) h).
       rewrite RoundPath.at_index in q;exact q. }
 pose proof(all_elim _ _ len all)as out;rewrite point_at in out;exact(imp_elim _ _ _ out(reflexive _ _)).
Qed.

Lemma root_price G e v (cert:derives G(CutSpine.certified e(CutSpine.tip v)))
 (width:derives G(Le(e 1)(e 7))):derives G(Le(CutSpine.tip v)(CutSpine.word e)).
Proof.
 apply CutAppDescent.tip_paid;intros [|[|[|[|[|i]]]]] idx;try lia.
 1,2:eapply transitive;[|exact width].
 all:lazymatch goal with |-derives _ (Le (?r ?j) _)=>exact(CutAppBase.field G e r j ltac:(lia)cert)end.
Qed.
Theorem from_path G mode e z T len start finish (bank:derives G(Step.bank mode e z))
 (fits:derives G(Le(CutSpine.tip start)(CutSpine.word e)))(base:derives G(State.account(e 1)z start))
 (walk:derives G(CutSpine.path mode e T(CutSpine.tip start)len(CutSpine.tip finish))):
 derives G(State.account(e 1)z finish).
Proof.
 pose(facts:=and_right _ _ _(and_left _ _ _ walk)).
 pose(state:=State.put G e start z T Zero(transitive _ _ _ _ fits(and_left _ _ _(and_right _ _ _ bank)))(and_left _ _ _ facts)base).
 apply(State.read G e finish z T len(run G mode e z T len bank(and_left _ _ _(and_right _ _ _ facts))state)
  (and_right _ _ _(and_right _ _ _ facts))).
Qed.
Print Assumptions from_path.
