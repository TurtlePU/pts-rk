(** Bounded induction on the original length, reading each existing edge. *)
From Stdlib Require Import List Lia.
From ManuscriptCutTip Require Scoped Step TipState.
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
Definition point (e:env) R T length:=Imp(Le(Var 0)(shift_term length))(TipState.state(mapped shift_term e)(shift_term R)(shift_term T)(Var 0)).
Lemma state_ext e g R T i(h:forall j,e j=g j):TipState.state e R T i=TipState.state g R T i.
Proof. unfold TipState.state,locals;rewrite h;f_equal;apply call_ext;intro j;unfold mapped;now rewrite h. Qed.
Lemma point_at e R T len i:inst i(point e R T len)=Imp(Le i len)(TipState.state e R T i).
Proof. unfold point,inst;cbn[subst_formula];rewrite TipState.state_sub,!ArithmeticEquality.instantiate_shift_term;f_equal;apply state_ext;intro;apply ArithmeticEquality.instantiate_shift_term. Qed.
Theorem run G e R T len (bank:derives G(Step.tables e R))(length_fits:derives G(Le len(e 1)))
 (lines:derives G(rows(CutSpine.edge_code true)T(CutSpine.word e)len e))(root:derives G(TipState.state e R T Zero)):
 derives G(TipState.state e R T len).
Proof.
 assert(all:derives G(All(point e R T len))).
 { apply induct.
   - apply bounded_imp;[constructor|apply TipState.small].
   - rewrite point_at;apply imp_intro,under,root.
   - apply all_intro,imp_intro,imp_intro.
     unfold point at 1;cbn[subst_formula];rewrite TipState.state_sub,!ArithmeticOrderDeductions.next_shift.
     rewrite(state_ext (mapped(st next_subst)(mapped shift_term e))(mapped shift_term e))by(intro;apply ArithmeticOrderDeductions.next_shift).
     pose proof(renaming _ _ S bank)as b;rewrite Step.tables_ren in b.
     pose proof(renaming _ _ S lines)as l;rewrite rows_ren in l.
     pose proof(renaming _ _ S length_fits)as fits.
     match goal with |-derives ?J _=>assert(h:derives J(Le(Succ(Var 0))(shift_term len)))
       by(eapply ArithmeticFiniteChoiceConstruction.same_formula;[apply here|cbn[subst_formula subst_term next_subst];rewrite ?ArithmeticOrderDeductions.next_shift;reflexivity])end.
     eapply(Step.line _ (mapped shift_term e)(shift_term R)(shift_term T)(Var 0)).
     + do 2 apply under;exact b.
     + eapply transitive;[exact h|do 2 apply under;exact fits].
     + eapply imp_elim;[apply under,here|apply ArithmeticCallBounds.forget_successor,h].
     + pose(q:=ArithmeticPrefixRules.use_row _ _ _ _ ltac:(do 2 apply under;exact l) h).
       rewrite RoundPath.at_index in q;exact q. }
 pose proof(all_elim _ _ len all)as out;rewrite point_at in out;exact(imp_elim _ _ _ out(reflexive _ _)).
Qed.

Definition seed(e:env)n:env:=fun i=>if Nat.eqb i 5 then n else CutAppBase.base e i.
Theorem from_path G e R T len x n (bank:derives G(Step.tables e R))(geometry:derives G(CutFrames.geometry e))
 (orig:derives G(model(e 1)(e 2)(Succ(e 1))))(length_fits:derives G(Le len(e 1)))
 (num:derives G(fact(e 2)(Succ(e 1))Natural[e 12;n]))(scope:derives G(fact(e 2)(Succ(e 1))Scope[n;e 16]))
 (walk:derives G(CutSpine.path true e T(CutSpine.cut_base e)len x)):derives G(TipState.state e R T len).
Proof.
 pose(fixdata:=and_right _ _ _ geometry).
 pose(wb:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ fixdata)))).
 pose(cert:=and_left _ _ _ geometry);pose(path:=and_right _ _ _(and_left _ _ _ walk)).
 pose(dst:=and_left _ _ _ bank);pose(more:=and_right _ _ _ bank);pose(wq:=and_right _ _ _(and_right _ _ _ more)).
 assert(fields:forall i,i<5->derives G(Le(CutAppBase.base e i)(e 7))).
 { intros [|[|[|[|[|i]]]]] idx;try lia.
   1,2:eapply transitive;[|exact wb].
   all:lazymatch goal with |-derives _ (Le (?r ?j) _)=>exact(CutAppBase.field G e r j ltac:(lia)cert)end. }
 pose(base:=CutAppDescent.tip_paid G e(CutAppBase.base e)fields).
 eapply(run G e R T len bank length_fits(and_left _ _ _(and_right _ _ _ path))).
 eapply(TipState.put G e(seed e n)R T Zero).
 - exact(transitive _ _ _ _ base wq).
 - exact(and_left _ _ _ path).
 - eapply ArithmeticModelCarrier.original_fact;[|exact orig|exact dst|exact num].
   exact(transitive _ _ _ _ wb(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(e 7)) wq)).
 - exact(Scoped.root G(e 1)(e 2)R n(e 16)orig(and_left _ _ _ more)scope).
Qed.
Print Assumptions from_path.
