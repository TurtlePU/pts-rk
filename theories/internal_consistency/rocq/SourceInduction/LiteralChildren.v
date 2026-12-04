(** The two existential variables per list cell name its actual head and
    tail. Thus a rule builder can reuse an original child proof code. *)
From SourceInduction Require Export PacketSchedule.
From PTSrk.SelfConsistency Require Export ArithmeticBoundedClauseSyntax ArithmeticWitnessAssignments
 ArithmeticInductionSyntax ArithmeticClauseAssignments ArithmeticHornModelSubstitution ArithmeticCheckerArithmetization.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.
Local Abbreviation rn := rename_term.
Local Abbreviation tree V R c j := (fact R (Succ V) Tree [c;j]).
Local Abbreviation digit := ArithmeticBoundedDigits.digitF.

Definition cell P V R q cs j x tail rest := And (Eq (pair_term x tail) cs)
 (And (tree V R x j) (And (packet P q x j) rest)).
Lemma cell_ren P V R q cs j x t A f : rename_formula f (cell P V R q cs j x t A) =
 cell P (rn f V) (rn f R) (rn f q) (rn f cs) (rn f j) (rn f x) (rn f t) (rename_formula f A).
Proof. unfold cell; cbn [rename_formula]; rewrite ArithmeticCallSyntax.pair_rename,fact_rename,packet_ren; reflexivity. Qed.
Lemma cell_sub P V R q cs j x t A s : subst_formula s (cell P V R q cs j x t A) =
 cell P (subst_term s V) (subst_term s R) (subst_term s q) (subst_term s cs) (subst_term s j)
 (subst_term s x) (subst_term s t) (subst_formula s A).
Proof. unfold cell; cbn [subst_formula]; rewrite fact_subst,packet_sub; reflexivity. Qed.

Fixpoint slots n P V R q cs (js:list term) := match n,js with
 | S m,j::tail => ArithmeticBoundedQuantifierBlocks.exists_block 2 V (cell P (up 2 V) (up 2 R) (up 2 q) (up 2 cs)
     (up 2 j) (Var 1) (Var 0) (slots m P (up 2 V) (up 2 R) (up 2 q) (Var 0) (map (up 2) tail)))
 | _,_ => fact R (Succ V) Children [cs;codes []]
 end.
Lemma slots_ren n P : forall V R q cs js f, rename_formula f (slots n P V R q cs js) =
 slots n P (rn f V) (rn f R) (rn f q) (rn f cs) (map (rn f) js).
Proof.
 induction n; intros V R q cs [|j js] f; cbn [slots map]; try (rewrite fact_rename; reflexivity).
 rewrite block_rename,cell_ren,IHn,!up_rename. rewrite !map_map.
 replace (map _ js) with (map (fun t=>up 2 (rn f t)) js) by (apply map_ext; intro t; symmetry; apply up_rename).
 reflexivity.
Qed.
Lemma slots_sub n P : forall V R q cs js s, subst_formula s (slots n P V R q cs js) =
 slots n P (subst_term s V) (subst_term s R) (subst_term s q) (subst_term s cs) (map (subst_term s) js).
Proof.
 induction n; intros V R q cs [|j js] s; cbn [slots map]; try (rewrite fact_subst; reflexivity).
 rewrite ArithmeticGroundHornSyntax.block_subst,cell_sub,IHn,!ArithmeticGroundHornSyntax.lifted_up. rewrite !map_map.
 replace (map _ js) with (map (fun t=>up 2 (subst_term s t)) js) by (apply map_ext; intro t; symmetry; apply ArithmeticGroundHornSyntax.lifted_up).
 reflexivity.
Qed.

Lemma install_cell n P G V R q cs j js x t
 (BX:derives G (Le x V)) (BT:derives G (Le t V))
 (C:derives G (cell P V R q cs j x t (slots n P V R q t js))) :
 derives G (slots (S n) P V R q cs (j::js)).
Proof.
 cbn [slots]. pose (a:=fun n:nat=>match n with 0=>t|_=>x end).
 eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ a).
 - intros [|[|i]] small; try lia; assumption.
 - rewrite cell_sub,slots_sub,!ArithmeticLocalAssignments.assign_up,map_map.
 replace (map _ js) with js by (rewrite <-map_id at 1; apply map_ext; intro s; symmetry; apply ArithmeticLocalAssignments.assign_up).
 exact C.
Qed.

Definition children V R cs js := fact R (Succ V) Children [cs;codes js].
Lemma children_ren V R cs js f : rename_formula f (children V R cs js) =
 children (rn f V) (rn f R) (rn f cs) (map (rn f) js).
Proof. unfold children; rewrite fact_rename,<-ArithmeticTypedSourceApplicationRules.codes_rename; reflexivity. Qed.

(** Keep the entire raw induction history behind this interface. Its only
    permitted use here is at an accepted code strictly below the parent. *)
Definition history k P G e c := derives G (ArithmeticInductionSyntax.before (property (template k P) e) c).
Lemma history_move k P G e c J f (m:extends G J f) (past:history k P G e c) :
 history k P J (acted f e) (rn f c).
Proof. pose proof (m _ past) as H; rewrite ArithmeticInductionSyntax.before_rename,property_rename in H; exact H. Qed.

Ltac moved m H name :=
 pose proof (m _ H) as name;
 cbn [rename_formula] in name;
 rewrite ?model_rename,?binary_ren,?children_ren,?fact_rename,?ArithmeticCallSyntax.pair_rename,
 ?index_ren,?ArithmeticBoundedDigitSubstitution.bounded_digit_rename,?frame_ren,
 ?ArithmeticTermTowerBounds.iterate_rename,?packet_ren,?ArithmeticTypedSourceApplicationRules.codes_rename in name;
 cbn [rename_term map] in name.

Lemma with_head G V R cs j js Z (M:derives G (model V R (Succ V)))
 (C:derives G (children V R cs (j::js)))
 (use:forall J f,extends G J f -> forall x t, derives J (Eq (pair_term x t) (rn f cs)) ->
   derives J (tree (rn f V) (rn f R) x (rn f j)) ->
   derives J (children (rn f V) (rn f R) t (map (rn f) js)) -> derives J (rename_formula f Z)):
 derives G Z.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate; [|exact (ArithmeticTypedSourceTreeViews.unpack_head G V R cs j (codes js) M C)].
 apply (use _ _ (under_block 2 G V _) (Var 1) (Var 0)).
 - eapply and_left; apply here.
 - eapply and_left; eapply and_right; apply here.
 - unfold children; rewrite <-ArithmeticTypedSourceApplicationRules.codes_rename; do 2 eapply and_right; apply here.
Qed.

Theorem collect n k P : forall G e c cs js p len i q, length js=n ->
 history k P G e c -> derives G (model (e 0) (e 1) (Succ (e 0))) ->
 derives G (Le cs c) -> derives G (children (e 0) (e 1) cs js) ->
 derives G (binary_row (e 0) (e 1) cs p len) ->
 derives G (Le (index k (e 6) len) i) -> derives G (Le i (e 2)) ->
 derives G (Le q (e 3)) -> derives G (digit (e 5) (e 4) i q) ->
 derives G (slots n P (e 0) (e 1) q cs js).
Proof.
 induction n as [|n rec]; intros G e c cs [|j js] p len i q arity past M limit listrow bin idx top cap D;
 try discriminate; [exact listrow|].
 apply (with_head _ _ _ _ _ _ _ M listrow); intros J f m x t E X T.
 moved m M M1. moved m bin B1.
 assert (pairbin:derives J (binary_row (rn f (e 0)) (rn f (e 1)) (pair_term x t) (rn f p) (rn f len))).
 { eapply ArithmeticFactTransport.transport; [|exact B1].
   split; [apply symmetry; exact E|split; [apply eq_reflexivity|split; [apply eq_reflexivity|exact tt]]]. }
 rewrite slots_ren. cbn [map]. eapply (split_pair _ _ _ _ _ _ _ _ M1 pairbin).
 intros K g v px lx pt lt EL ER lengths. rewrite slots_ren. cbn [map].
 moved v X XX. moved v T TT. moved v E EE. moved v M1 MM.
 moved m limit L1. moved v L1 LL. moved m idx I1. moved v I1 II.
 moved m top H1. moved v H1 HH. moved m cap Q1. moved v Q1 QQ.
 moved m D D1. moved v D1 DD.
 pose (env:=acted g (acted f e)).
 pose proof (history_move _ _ _ _ _ _ _ v (history_move _ _ _ _ _ _ _ m past)) as past2.
 assert (below:derives K (Le (Succ (rn g x)) (rn g (rn f c)))).
 { eapply transitive; [|exact LL]. eapply right_equality; [exact EE|apply ArithmeticPairDeductions.left_bound]. }
 pose proof (prior _ _ _ _ _ _ past2 below XX) as sch. rewrite template_exact in sch.
 apply (install_cell _ _ _ _ _ _ _ _ _ (rn g x) (rn g t)).
 - apply ArithmeticDiscreteOrder.reflects; exact (field_bound _ _ _ _ _ 0 XX).
 - apply ArithmeticDiscreteOrder.reflects; exact (field_bound _ _ _ _ _ 0 TT).
 - apply and_intro; [exact EE|apply and_intro; [exact XX|apply and_intro]].
   + eapply (answer k P _ env); [exact sch|exact EL| |exact HH|exact QQ|exact DD].
     eapply transitive; [|exact II]. apply index_mono,ArithmeticCallBounds.forget_successor; exact (left_gap _ _ _ _ lengths).
   + eapply (rec _ env (rn g (rn f c))); [rewrite !length_map; cbn in arity; lia|exact past2|exact MM| |exact TT|exact ER| |exact HH|exact QQ|exact DD].
     * eapply transitive; [|exact LL]. eapply right_equality; [exact EE|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
     * eapply transitive; [|exact II]. apply index_mono,ArithmeticCallBounds.forget_successor; exact (right_gap _ _ _ _ lengths).
Qed.
Print Assumptions collect.
