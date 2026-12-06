(** Bounded induction reads consecutive binder edges from the supplied tape. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedLookup Require Digit.
From ManuscriptCutTip Require Step.
From ManuscriptFormationGraph Require CutSpine.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From PTSrk.SelfConsistency Require Import ArithmeticPrefixRules ArithmeticBoundedDigits ArithmeticFiniteChoiceConstruction
 ArithmeticInductionSyntax ArithmeticCallBounds ArithmeticFiniteComprehension ArithmeticClauseInvariant ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Record assumptions := Assumptions {
 global : env->env->formula;
 global_ren : forall e p f,rename_formula f(global e p)=global(mapped(rn f)e)(mapped(rn f)p)
}.
Definition advance mode F A:=forall G e p i v x y,derives G(global F e p)->derives G(Le(Succ i)(e 1))->
 derives G(CutSpine.link mode e v i x y)->derives G(Digit.holds A p v i)->
 derives G(Digit.holds A p(Step.next v)(Succ i)).
Lemma word_ren e f:rn f(CutSpine.word e)=CutSpine.word(mapped(rn f)e).
Proof. apply ArithmeticTermTowerBounds.iterate_rename. Qed.
Lemma line G mode F A e p T i (respect:Digit.respects A)(step:advance mode F A)(funds:derives G(global F e p))
 (cap:derives G(Le(Succ i)(e 1)))(old:derives G(Digit.state A p T(CutSpine.word e)i))
 (one:derives G(RoundPath.line(CutSpine.edge_code mode)T(CutSpine.word e)i e)):
 derives G(Digit.state A p T(CutSpine.word e)(Succ i)).
Proof.
 eapply(RoundPath.read_line _ _ _ _ _ _ _ one);intros J f mv x y xb yb d;rewrite Digit.state_ren,word_ren.
 pose proof(mv _ old)as prev;rewrite Digit.state_ren,word_ren in prev.
 pose proof(mv _ funds)as bank;rewrite global_ren in bank.
 pose(action:=and_right _ _ _(and_right _ _ _ d));rewrite CutSpine.edge_at in action.
 pose proof(and_intro _ _ _ yb(and_intro _ _ _ (and_left _ _ _ d)(and_left _ _ _(and_right _ _ _ d))))as ends;rewrite word_ren in ends.
 change(derives J(Step.digits(mapped(rn f)e)(rn f T)(rn f i)x y))in ends.
 eapply(RoundLogic.eliminate J 12 _ (CutSpine.template mode)[rn f i;x;y](mapped(rn f)e) _ action).
 intros K g mg v _ data;cbn [map]in data;rewrite CutSpine.link_at in data;rewrite Digit.state_ren,word_ren.
 pose proof(mg _ prev) as state;rewrite Digit.state_ren,word_ren in state.
 pose proof(mg _ bank)as b;rewrite global_ren in b.
 pose proof(mg _ ends)as en;rewrite Step.digits_ren in en.
 pose(parts:=and_right _ _ _ data);cbn [ArithmeticClauseInvariant.formulas]in parts.
 pose(start:=and_left _ _ _ parts);pose(last:=and_left _ _ _(and_right _ _ _ parts)).
 eapply(Digit.put _ _ _ _ _ _(Step.next v)).
 - exact(left_equality _ _ _ _ last(and_left _ _ _ en)).
 - exact(ArithmeticFiniteComprehension.value_equality _ _ _ _ _ _ last(and_right _ _ _(and_right _ _ _ en))).
 - eapply step;[exact b|exact(mg _ (mv _ cap))|exact data|].
   eapply Digit.read;[exact respect|exact state|].
   exact(ArithmeticFiniteComprehension.value_equality _ _ _ _ _ _ start(and_left _ _ _(and_right _ _ _ en))).
Qed.
Definition point A p T W len:=Imp(Le(Var 0)(shift_term len))
 (Digit.state A(mapped shift_term p)(shift_term T)(shift_term W)(Var 0)).
Lemma ext A p q T W i(h:forall j,p j=q j):Digit.state A p T W i=Digit.state A q T W i.
Proof. unfold Digit.state,locals;f_equal;apply call_ext;intro j;unfold mapped;now rewrite h. Qed.
Lemma at_point A p T W len i:inst i(point A p T W len)=Imp(Le i len)(Digit.state A p T W i).
Proof. unfold point,inst;cbn [subst_formula];rewrite Digit.state_sub,!ArithmeticEquality.instantiate_shift_term;f_equal;
 apply ext;intro;apply ArithmeticEquality.instantiate_shift_term. Qed.
Theorem walk G mode F A e p T len before after (small:bounded A)(respect:Digit.respects A)(step:advance mode F A)
 (bank:derives G(global F e p))(fit:derives G(Le(CutSpine.tip before)(CutSpine.word e)))(cap:derives G(Le len(e 1)))
 (path:derives G(CutSpine.path mode e T(CutSpine.tip before)len(CutSpine.tip after)))
 (seed:derives G(Digit.holds A p before Zero)):derives G(Digit.holds A p after len).
Proof.
 pose(facts:=and_right _ _ _(and_left _ _ _ path));pose(lines:=and_left _ _ _(and_right _ _ _ facts)).
 assert(all:derives G(All(point A p T(CutSpine.word e)len))).
 { apply induct.
   - apply bounded_imp;[constructor|apply Digit.small,small].
   - rewrite at_point;apply imp_intro,under;eapply Digit.put;[exact fit|exact(and_left _ _ _ facts)|exact seed].
   - apply all_intro,imp_intro,imp_intro.
     unfold point at 1;cbn [subst_formula];rewrite Digit.state_sub,!ArithmeticOrderDeductions.next_shift.
     rewrite(ext A (mapped(st next_subst)(mapped shift_term p))(mapped shift_term p)) by(intro;apply ArithmeticOrderDeductions.next_shift).
     pose proof(renaming _ _ S bank)as b;rewrite global_ren in b.
     pose proof(renaming _ _ S lines)as l;rewrite rows_ren,word_ren in l.
     pose proof(renaming _ _ S cap)as c.
     match goal with |-derives ?J _=>assert(h:derives J(Le(Succ(Var 0))(shift_term len)))
       by(eapply ArithmeticFiniteChoiceConstruction.same_formula;[apply here|cbn[subst_formula subst_term next_subst];rewrite ?ArithmeticOrderDeductions.next_shift;reflexivity])end.
     eapply(line _ mode F A(mapped shift_term e)(mapped shift_term p)(shift_term T)(Var 0) respect step).
     + do 2 apply under;exact b.
     + eapply transitive;[exact h|do 2 apply under;exact c].
     + eapply imp_elim;[apply under,here|apply ArithmeticCallBounds.forget_successor,h].
     + pose(q:=ArithmeticPrefixRules.use_row _ _ _ _ ltac:(do 2 apply under;exact l) h).
       rewrite RoundPath.at_index in q;exact q. }
 pose proof(all_elim _ _ len all)as out;rewrite at_point in out.
 eapply Digit.read;[exact respect|exact(imp_elim _ _ _ out(reflexive _ _))|exact(and_right _ _ _(and_right _ _ _ facts))].
Qed.
Print Assumptions walk.
