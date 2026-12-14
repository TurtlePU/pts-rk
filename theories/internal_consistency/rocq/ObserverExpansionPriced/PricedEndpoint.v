(** Allocate the demand walk, observer and exact cost checker inside EA. *)
From Stdlib Require Import List.
From ObserverExpansionPriced Require Export PricedGraft.
From ObserverExpansion Require Rows WalkCollect WalkProgram WalkObserver.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedBlockMapping ArithmeticFiniteSetActions.
From PTSrk.FiniteObservations Require ArgumentSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation capacity:=ArithmeticFiniteSetActions.capacity.

Lemma accepted_ren V H U K a E s q d p k f:rename_formula f(accepted V H U K true a E s q d p k)=
 accepted(rn f V)(rn f H)(rn f U)(rn f K)true(rn f a)(rn f E)(rn f s)(rn f q)(rn f d)(rn f p)(rn f k).
Proof. unfold accepted,ask,wt;cbn [rename_formula fst snd];rewrite !fact_rename;reflexivity. Qed.
Local Ltac lift mv h:=let v:=fresh in pose proof(mv _ h) as v;
 rewrite ?accepted_ren,?CostProgram.model_ren,?ArgumentSelection.model_rename,?ArithmeticCheckerFacts.model_rename,?fact_rename in v;
 cbn [rename_formula rename_term map] in v;rewrite ?observer_ren,?walk_ren,?cost_ren_width in v;exact v.

Section Scheduled.
Variables (G:list formula)(W R V H U K X T B a E A b u y q d p k:term).
Hypotheses (raw:derives G(model W R(Succ W)))(old:derives G(ObservationProgram.model V R(Succ W)H))
 (cm:derives G(CostProgram.model U K))(wf:derives G(Le W B))(vf:derives G(Le V B))(af:derives G(Le A B))
 (space:derives G(Le(WalkCollect.width B)X))(room:derives G(Le(WalkObserver.width V B X)T))
 (cut:derives G(fact R(Succ W)Substitute[Zero;u;b;y]))(input:derives G(accepted V H U K true a E y q d p k)).
Lemma with_walk S L (dest:derives G(ObservationProgram.model T R(Succ W)S))
 (measure:derives G(CostProgram.model(ScratchPrice.width X k)L)):
 derives G(packet X T S(ScratchPrice.width X k)L a E A b u q p k).
Proof.
 eapply ex_elim;[exact(WalkProgram.build G X R W)|].
 match goal with |-derives (?F::_) _=>pose(mv:=Rows.under_binder G F);pose(wm:=and_right _ _ _ (here (map shift_formula G) F)) end.
 unfold shift_formula;rewrite packet_ren,cost_ren_width.
 eapply(from_models _ (sh W)(sh R)(sh V)(sh H)(sh U)(sh K)(sh X)(Var 0)(sh T)(sh S)(sh L)(sh B)
   (sh a)(sh E)(sh A)(sh b)(sh u)(sh y)(sh q)(sh d)(sh p)(sh k));
 first [exact wm|lift mv raw|lift mv old|lift mv cm|lift mv dest|lift mv measure|lift mv wf|lift mv vf|lift mv af|
 lift mv space|lift mv room|lift mv cut|lift mv input].
Qed.
End Scheduled.

Definition measured X T S Y a E A b u q p k:=BEx(capacity(Succ Y))
 (And(CostProgram.model(sh Y)(Var 0))
 (packet(sh X)(sh T)(sh S)(sh Y)(Var 0)(sh a)(sh E)(sh A)(sh b)(sh u)(sh q)(sh p)(sh k))).
Definition output W R X T Y a E A b u q p k:=BEx(capacity(Succ T))
 (And(ObservationProgram.model(sh T)(sh R)(Succ(sh W))(Var 0))
 (measured(sh X)(sh T)(Var 0)(sh Y)(sh a)(sh E)(sh A)(sh b)(sh u)(sh q)(sh p)(sh k))).

Lemma with_cost G W R V H U K X T S B a E A b u y q d p k
 (raw:derives G(model W R(Succ W)))(old:derives G(ObservationProgram.model V R(Succ W)H))
 (cm:derives G(CostProgram.model U K))(dest:derives G(ObservationProgram.model T R(Succ W)S))
 (wf:derives G(Le W B))(vf:derives G(Le V B))(af:derives G(Le A B))
 (space:derives G(Le(WalkCollect.width B)X))(room:derives G(Le(WalkObserver.width V B X)T))
 (cut:derives G(fact R(Succ W)Substitute[Zero;u;b;y]))(input:derives G(accepted V H U K true a E y q d p k)):
 derives G(measured X T S(ScratchPrice.width X k)a E A b u q p k).
Proof.
 unfold measured;eapply(ArithmeticBoundedBlockMapping.map_block 1);[|exact(CostProgram.build G(ScratchPrice.width X k))].
 apply and_intro;[apply here|].
 match goal with |-derives (?mat::_) _=>pose(mv:=Rows.under_block 1 G(capacity(Succ(ScratchPrice.width X k)))mat) end.
 eapply(with_walk _ (sh W)(sh R)(sh V)(sh H)(sh U)(sh K)(sh X)(sh T)(sh B)
   (sh a)(sh E)(sh A)(sh b)(sh u)(sh y)(sh q)(sh d)(sh p)(sh k));
 first [apply here|lift mv raw|lift mv old|lift mv cm|lift mv dest|lift mv wf|lift mv vf|lift mv af|
 lift mv space|lift mv room|lift mv cut|lift mv input].
Qed.

Lemma allocate G W R V H U K X T B a E A b u y q d p k
 (raw:derives G(model W R(Succ W)))(old:derives G(ObservationProgram.model V R(Succ W)H))
 (cm:derives G(CostProgram.model U K))(wf:derives G(Le W B))(vf:derives G(Le V B))(af:derives G(Le A B))
 (space:derives G(Le(WalkCollect.width B)X))(room:derives G(Le(WalkObserver.width V B X)T))
 (cut:derives G(fact R(Succ W)Substitute[Zero;u;b;y]))(input:derives G(accepted V H U K true a E y q d p k)):
 derives G(output W R X T(ScratchPrice.width X k)a E A b u q p k).
Proof.
 unfold output;eapply(ArithmeticBoundedBlockMapping.map_block 1);[|exact(ObservationProgram.build_table G T R(Succ W))].
 apply and_intro;[apply here|].
 match goal with |-derives (?mat::_) _=>pose(mv:=Rows.under_block 1 G(capacity(Succ T))mat) end.
 eapply(with_cost _ (sh W)(sh R)(sh V)(sh H)(sh U)(sh K)(sh X)(sh T)(Var 0)(sh B)
   (sh a)(sh E)(sh A)(sh b)(sh u)(sh y)(sh q)(sh d)(sh p)(sh k));
 first [apply here|lift mv raw|lift mv old|lift mv cm|lift mv wf|lift mv vf|lift mv af|
 lift mv space|lift mv room|lift mv cut|lift mv input].
Qed.

Definition base W V A:=pair_term W(pair_term V A).
Definition result W R V a E A b u q p k:=
 let B:=base W V A in let X:=WalkCollect.width B in let T:=WalkObserver.width V B X in
 output W R X T(ScratchPrice.width X k)a E A b u q p k.
Theorem construct G W R V H U K a E A b u y q d p k
 (raw:derives G(model W R(Succ W)))(old:derives G(ObservationProgram.model V R(Succ W)H))
 (cm:derives G(CostProgram.model U K))(cut:derives G(fact R(Succ W)Substitute[Zero;u;b;y]))
 (input:derives G(accepted V H U K true a E y q d p k)):
 derives G(result W R V a E A b u q p k).
Proof.
 unfold result;eapply (allocate _ W R V H U K _ _ (base W V A) a E A b u y q d p k);
 first [exact raw|exact old|exact cm|exact cut|exact input|apply reflexive|idtac].
 - apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound.
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|
   apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|
   apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
Qed.
Definition sentence:=let W:=Var 15 in let R:=Var 14 in let V:=Var 13 in let H:=Var 12 in
 let U:=Var 11 in let K:=Var 10 in let a:=Var 9 in let E:=Var 8 in let A:=Var 7 in let b:=Var 6 in
 let u:=Var 5 in let y:=Var 4 in let q:=Var 3 in let d:=Var 2 in let p:=Var 1 in let k:=Var 0 in Nat.iter 16 All
 (Imp(model W R(Succ W))(Imp(ObservationProgram.model V R(Succ W)H)(Imp(CostProgram.model U K)
 (Imp(fact R(Succ W)Substitute[Zero;u;b;y])(Imp(accepted V H U K true a E y q d p k)(result W R V a E A b u q p k)))))).
Theorem universal:derives [] sentence.
Proof. do 16 apply all_intro;do 5 apply imp_intro;eapply construct;
 first [apply here|apply under,here|do 2 apply under;apply here|do 3 apply under;apply here|do 4 apply under;apply here].
Qed.
Print Assumptions construct.
Print Assumptions universal.
