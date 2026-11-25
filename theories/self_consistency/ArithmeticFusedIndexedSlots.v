(** Residual validity for the value of each original declaration and the
    compact replacement of that declaration's actual classifier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedInsertionPaths ArithmeticFusedScopedPaths ArithmeticFusedResidualObservation ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticFusedIndexedSlots.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module V:=ArithmeticFusedResidualObservation.ArithmeticFusedResidualObservation.
Local Abbreviation rn:=rename_term. Local Abbreviation sb:=subst_term.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Definition result Q seed g n D y B:=V.validity Q seed g (ArithmeticFusedInsertionPaths.node Zero n D y B).
Definition point O K Q seed g k C n D E i A y B:=Imp (Le (Succ i) k) (Imp (lookup O C i A)
 (Imp (get K E i y) (Imp (replaced K Zero n E A B) (result Q seed g n D y B)))).
Definition box O K:=Add (syntax_bound O) (worker_bound K).
Definition slots O K Q seed g k C n D E:=alls 4 (box O K)
 (point (up_parameters 4 O) (up_parameters 4 K) (W.up0 4 Q) (up 4 seed) (up 4 g) (up 4 k) (up 4 C)
 (up 4 n) (up 4 D) (up 4 E) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma result_ren Q seed g n D y B f:rename_formula f (result Q seed g n D y B)=
 result (W.ren f Q) (rn f seed) (rn f g) (rn f n) (rn f D) (rn f y) (rn f B).
Proof. unfold result;rewrite V.validity_ren,ArithmeticFusedInsertionPaths.node_ren;reflexivity. Qed.
Lemma result_sub Q seed g n D y B f:subst_formula f (result Q seed g n D y B)=
 result (W.sub f Q) (sb f seed) (sb f g) (sb f n) (sb f D) (sb f y) (sb f B).
Proof. unfold result;rewrite V.validity_sub,ArithmeticFusedScopedPaths.node_sub;reflexivity. Qed.
Lemma point_ren O K Q seed g k C n D E i A y B f:rename_formula f (point O K Q seed g k C n D E i A y B)=
 point (rename_parameters f O) (rename_parameters f K) (W.ren f Q) (rn f seed) (rn f g) (rn f k) (rn f C)
 (rn f n) (rn f D) (rn f E) (rn f i) (rn f A) (rn f y) (rn f B).
Proof. unfold point;cbn [rename_formula];rewrite lookup_rename,get_rename,replaced_rename,result_ren;reflexivity. Qed.
Lemma point_sub O K Q seed g k C n D E i A y B f:subst_formula f (point O K Q seed g k C n D E i A y B)=
 point (subst_parameters f O) (subst_parameters f K) (W.sub f Q) (sb f seed) (sb f g) (sb f k) (sb f C)
 (sb f n) (sb f D) (sb f E) (sb f i) (sb f A) (sb f y) (sb f B).
Proof. unfold point;cbn [subst_formula];rewrite lookup_subst,get_subst,replaced_subst,result_sub;reflexivity. Qed.
Lemma slots_ren O K Q seed g k C n D E f:rename_formula f (slots O K Q seed g k C n D E)=
 slots (rename_parameters f O) (rename_parameters f K) (W.ren f Q) (rn f seed) (rn f g) (rn f k) (rn f C)
 (rn f n) (rn f D) (rn f E).
Proof. unfold slots;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,!up_parameters_rename,W.ren_up,
 !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma slots_sub O K Q seed g k C n D E f:subst_formula f (slots O K Q seed g k C n D E)=
 slots (subst_parameters f O) (subst_parameters f K) (W.sub f Q) (sb f seed) (sb f g) (sb f k) (sb f C)
 (sb f n) (sb f D) (sb f E).
Proof. unfold slots;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,!up_parameters_subst,W.sub_up,
 !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma slots_bounded O K Q seed g k C n D E:bounded (slots O K Q seed g k C n D E).
Proof. apply alls_bounded;unfold point,result;repeat first[apply bounded_imp|apply bounded_le|apply lookup_bounded|
 apply get_bounded|apply replaced_bounded|apply V.validity_bounded]. Qed.
Definition use G O K Q seed g k C n D E i A y B (h:derives G (slots O K Q seed g k C n D E))
 (bi:derives G (Le (Succ i) k)) (lk:derives G (lookup O C i A)) (value:derives G (get K E i y))
 (class:derives G (replaced K Zero n E A B)):derives G (result Q seed g n D y B).
Proof.
 pose (a:=fun z=>match z with 0=>B|1=>y|2=>A|_=>i end).
 assert (fits:forall j,j<4->derives G (Le (a j) (box O K))).
 { intros [|[|[|[|j]]]] hj;cbn [a];try lia;unfold box.
   all: eapply transitive;[apply ArithmeticDiscreteOrder.reflects|].
   - exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [Zero;n;E;A;B] 4 class).
   - apply ArithmeticDigitBounds.extend_left.
   - exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [E;i;y] 2 value).
   - apply ArithmeticDigitBounds.extend_left.
   - exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [C;i;A] 2 lk).
   - apply ArithmeticAdditionCancellation.extend_right.
   - exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [C;i;A] 1 lk).
   - apply ArithmeticAdditionCancellation.extend_right. }
 pose proof (ArithmeticUniversalBlocks.assigned 4 _ _ _ a fits h) as h0.
 rewrite point_sub,!parameters_assign,W.sub_assign,!ArithmeticLocalAssignments.assign_up in h0.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ h0 bi) lk) value) class).
Defined.
Definition introduce G O K Q seed g k C n D E
 (prove:forall H f, mv G H f->forall i A y B,
 derives H (Le (Succ i) (rn f k))->derives H (lookup (rename_parameters f O) (rn f C) i A)->
 derives H (get (rename_parameters f K) (rn f E) i y)->derives H (replaced (rename_parameters f K) Zero (rn f n) (rn f E) A B)->
 derives H (result (W.ren f Q) (rn f seed) (rn f g) (rn f n) (rn f D) y B)):
 derives G (slots O K Q seed g k C n D E).
Proof.
 unfold slots;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro,imp_intro.
 eapply (prove _ (fun j:nat=>4+j) _ (Var 3) (Var 2) (Var 1) (Var 0));
 [apply under,under,under,here|apply under,under,here|apply under,here|apply here].
 Unshelve. intros t ht;do 4 apply under;apply push;exact ht.
Defined.
End ArithmeticFusedIndexedSlots.
Print Assumptions ArithmeticFusedIndexedSlots.use.
Print Assumptions ArithmeticFusedIndexedSlots.introduce.
