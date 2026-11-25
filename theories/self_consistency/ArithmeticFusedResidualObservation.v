(** Charge retained and terminal insertions against one reach. At a node
    which spent [a], a terminal budget [e] offers the original observer
    on all its worlds provided [a+e] fits the original reach. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticDigitBounds
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallBounds
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureInsertions ArithmeticFusedFutureEntry
 ArithmeticTypedEnvironmentSyntax ArithmeticFusedInsertionPaths ArithmeticFusedScopedPaths
 ArithmeticFusedPathClosure ArithmeticFusedGradedPaths.
Module ArithmeticFusedResidualObservation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Module W := ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module P := ArithmeticFusedGradedPaths.ArithmeticFusedGradedPaths.
Local Abbreviation rn := rename_term.
Local Abbreviation sb := subst_term.
Local Abbreviation limit := ArithmeticFusedInsertionPaths.limit.
Local Abbreviation node := ArithmeticFusedInsertionPaths.node.
Local Abbreviation box Q := (ArithmeticFusedFutureInsertions.box (W.core Q)).

Definition window Q e := W.Parameters (W.core Q) (W.root Q) e (W.price Q).
Definition ask_at G Q n D t A d I k X u V e
 (ask:derives G (W.possible Q n D t A d I k X u V)) (fits:derives G (Le d e)):
 derives G (W.possible (window Q e) n D t A d I k X u V).
Proof.
 pose proof (and_left _ _ _ ask) as edge.
 pose proof (and_left _ _ _ edge) as guard.
 apply and_intro;[|exact (and_right _ _ _ ask)].
 apply and_intro;[|exact (and_right _ _ _ edge)].
 apply and_intro;[exact (and_left _ _ _ guard)|apply and_intro;[exact fits|exact (and_right _ _ _ (and_right _ _ _ guard))]].
Defined.

Definition narrow G Q e n D t A (small:derives G (Le e (W.reach Q)))
 (base:derives G (W.all Q n D t A)):derives G (W.all (window Q e) n D t A).
Proof.
 pose proof (push 6 (box Q) G _ base) as old;unfold raise in old;rewrite W.all_ren in old.
 pose proof (push 6 (box Q) G _ small) as bound.
 apply introduce,imp_intro.
 eapply (W.use _ (W.up0 6 Q) (up 6 n) (up 6 D) (up 6 t) (up 6 A) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[apply under;exact old|].
 match goal with |-derives (?h::?J) _ => pose proof (here J h) as current end.
 eapply (ask_at _ (W.up0 6 (window Q e)) _ _ _ _ _ _ _ _ _ _ (up 6 (W.reach Q)));[exact current|].
 eapply transitive;[exact (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ current))))|apply under;exact bound].
Defined.

Definition allowance Q a n D t A e := Imp (Le (Add a e) (W.reach Q)) (W.all (window Q e) n D t A).
Definition terminal Q a n D t A := alls 1 (W.reach Q)
 (allowance (W.up0 1 Q) (up 1 a) (up 1 n) (up 1 D) (up 1 t) (up 1 A) (Var 0)).
Lemma allowance_ren Q a n D t A e f : rename_formula f (allowance Q a n D t A e)=
 allowance (W.ren f Q) (rn f a) (rn f n) (rn f D) (rn f t) (rn f A) (rn f e).
Proof. unfold allowance;cbn [rename_formula];rewrite W.all_ren;reflexivity. Qed.
Lemma allowance_sub Q a n D t A e f : subst_formula f (allowance Q a n D t A e)=
 allowance (W.sub f Q) (sb f a) (sb f n) (sb f D) (sb f t) (sb f A) (sb f e).
Proof. unfold allowance;cbn [subst_formula];rewrite W.all_sub;reflexivity. Qed.
Lemma terminal_ren Q a n D t A f : rename_formula f (terminal Q a n D t A)=
 terminal (W.ren f Q) (rn f a) (rn f n) (rn f D) (rn f t) (rn f A).
Proof. unfold terminal;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,allowance_ren,W.ren_up,
 !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma terminal_sub Q a n D t A f : subst_formula f (terminal Q a n D t A)=
 terminal (W.sub f Q) (sb f a) (sb f n) (sb f D) (sb f t) (sb f A).
Proof. unfold terminal;rewrite ArithmeticUniversalBlocks.block_subst,allowance_sub,W.sub_up,
 !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma terminal_bounded Q a n D t A : bounded (terminal Q a n D t A).
Proof. apply alls_bounded,bounded_imp;[constructor|apply W.all_bounded]. Qed.

Definition select G Q a n D t A e (h:derives G (terminal Q a n D t A))
 (charge:derives G (Le (Add a e) (W.reach Q))) : derives G (W.all (window Q e) n D t A).
Proof.
 assert (small:derives G (Le e (W.reach Q))) by (eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact charge]).
 pose proof (ArithmeticUniversalBlocks.assigned 1 G _ _ (fun _=>e) (fun _ _=>small) h) as take.
 rewrite allowance_sub,W.sub_assign,!ArithmeticLocalAssignments.assign_up in take;exact (imp_elim _ _ _ take charge).
Defined.
Definition from_all G Q a n D t A (h:derives G (W.all Q n D t A)):derives G (terminal Q a n D t A).
Proof.
 pose proof (push 1 (W.reach Q) G _ h) as old;unfold raise in old;rewrite W.all_ren in old.
 apply introduce,imp_intro;apply narrow;[apply under,here|apply under;exact old].
Defined.
Definition at_zero G Q n D t A (h:derives G (terminal Q Zero n D t A)):derives G (W.all Q n D t A).
Proof.
 destruct Q as [core root e price];eapply (select G (W.Parameters core root e price) Zero n D t A e h).
 eapply left_equality;[apply ArithmeticEquality.symmetry,ArithmeticAdditionOrder.left_zero|apply reflexive].
Defined.

Definition post Q seed g x a n D t A := Imp (P.path Q seed g x (node a n D t A)) (terminal Q a n D t A).
Definition validity Q seed g x := alls 5 (limit Q)
 (post (W.up0 5 Q) (up 5 seed) (up 5 g) (up 5 x) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma post_ren Q seed g x a n D t A f : rename_formula f (post Q seed g x a n D t A)=
 post (W.ren f Q) (rn f seed) (rn f g) (rn f x) (rn f a) (rn f n) (rn f D) (rn f t) (rn f A).
Proof. unfold post;cbn [rename_formula];rewrite P.path_ren,ArithmeticFusedScopedPaths.node_ren,terminal_ren;reflexivity. Qed.
Lemma post_sub Q seed g x a n D t A f : subst_formula f (post Q seed g x a n D t A)=
 post (W.sub f Q) (sb f seed) (sb f g) (sb f x) (sb f a) (sb f n) (sb f D) (sb f t) (sb f A).
Proof. unfold post;cbn [subst_formula];rewrite P.path_sub,ArithmeticFusedScopedPaths.node_sub,terminal_sub;reflexivity. Qed.
Lemma validity_ren Q seed g x f : rename_formula f (validity Q seed g x)=
 validity (W.ren f Q) (rn f seed) (rn f g) (rn f x).
Proof. unfold validity;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,post_ren,ArithmeticFusedScopedPaths.limit_ren,
 W.ren_up,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma validity_sub Q seed g x f : subst_formula f (validity Q seed g x)=
 validity (W.sub f Q) (sb f seed) (sb f g) (sb f x).
Proof. unfold validity;rewrite ArithmeticUniversalBlocks.block_subst,post_sub,ArithmeticFusedScopedPaths.limit_sub,
 W.sub_up,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma validity_bounded Q seed g x : bounded (validity Q seed g x).
Proof. apply alls_bounded,bounded_imp;[apply P.path_bounded|apply terminal_bounded]. Qed.
Definition observe G Q seed g x a n D t A (good:derives G (validity Q seed g x))
 (h:derives G (P.path Q seed g x (node a n D t A))) : derives G (terminal Q a n D t A).
Proof.
 pose (f:=fun i=>match i with 0=>A|1=>t|2=>D|3=>n|_=>a end).
 assert (fits:forall i,i<5->derives G (Le (f i) (limit Q))).
 { intros [|[|[|[|[|i]]]]] hi;try lia;unfold f.
   all: eapply transitive;[|exact (and_left _ _ _ (and_right _ _ _ h))];
   first [exact (ArithmeticCallBounds.field 0 [a;n;D;t;A] G)|exact (ArithmeticCallBounds.field 1 [a;n;D;t;A] G)
     |exact (ArithmeticCallBounds.field 2 [a;n;D;t;A] G)|exact (ArithmeticCallBounds.field 3 [a;n;D;t;A] G)
     |exact (ArithmeticCallBounds.field 4 [a;n;D;t;A] G)]. }
 pose proof (ArithmeticUniversalBlocks.assigned 5 G _ _ f fits good) as take.
 rewrite post_sub,W.sub_assign,!ArithmeticLocalAssignments.assign_up in take;exact (imp_elim _ _ _ take h).
Defined.
Definition restrict G Q seed g x (h:derives G (P.validity Q seed g x)):derives G (validity Q seed g x).
Proof.
 pose proof (push 5 (limit Q) G _ h) as old;unfold raise in old;rewrite P.validity_ren in old.
 apply introduce,imp_intro,from_all;eapply P.observe;[apply under;exact old|apply here].
Defined.
Definition after_prefix G Q seed g x a n D t A e (good:derives G (validity Q seed g x))
 (h:derives G (P.path Q seed g x (node a n D t A))) (charge:derives G (Le (Add a e) (W.reach Q))):
 derives G (W.all (window Q e) n D t A).
Proof. exact (select _ _ _ _ _ _ _ _ (observe _ _ _ _ _ _ _ _ _ _ good h) charge). Defined.
Definition edge G Q seed g x a n D t A d I k X u V (good:derives G (validity Q seed g x))
 (h:derives G (P.path Q seed g x (node a n D t A))) (charge:derives G (Le (Add a d) (W.reach Q)))
 (ask:derives G (W.possible Q n D t A d I k X u V)):
 derives G (ArithmeticTypedEnvironmentSyntax.typing (ArithmeticFusedFutureEntry.readout (W.core Q)) (Add n d) X u V).
Proof.
 eapply (W.use _ (window Q d) n D t A d I k X u V);[exact (after_prefix _ _ _ _ _ _ _ _ _ _ _ good h charge)|
 eapply ask_at;[exact ask|apply reflexive]].
Defined.
End ArithmeticFusedResidualObservation.
Print Assumptions ArithmeticFusedResidualObservation.restrict.
Print Assumptions ArithmeticFusedResidualObservation.at_zero.
Print Assumptions ArithmeticFusedResidualObservation.after_prefix.
Print Assumptions ArithmeticFusedResidualObservation.edge.
