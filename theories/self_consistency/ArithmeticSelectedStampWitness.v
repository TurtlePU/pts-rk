(** One decoration simultaneously checks every binder and every visible
    declaration. Selecting different indices keeps the same witness. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticFusedZeroFrameWitnesses
 ArithmeticRankStampWitness ArithmeticRankStampNodes ArithmeticSelectedDeclarations ArithmeticSelectedStampStorage ArithmeticSelectedStampProgram
 ArithmeticGuardedStampProgram ArithmeticCheckerFacts ArithmeticCheckerProgram.
Module ArithmeticSelectedStampWitness.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticRankStampWitness.ArithmeticRankStampWitness
 ArithmeticSelectedStampStorage.ArithmeticSelectedStampStorage.
Module Y:=ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Record settings:=Settings { obs:Y.parameters; prefixes:O.parameters; ranks:term; selections:term; binders:term }.
Definition map_settings f X:=Settings (Y.map_parameters f (obs X)) (O.map_parameters f (prefixes X)) (f (ranks X)) (f (selections X)) (f (binders X)).
Definition ren f:=map_settings (rename_term f).
Definition sub f:=map_settings (subst_term f).
Definition lift k:=ren (fun i=>k+i).
Lemma ren_lift X k f:ren (lift_many k f) (lift k X)=lift k (ren f X).
Proof. destruct X;unfold lift,ren,map_settings;cbn [obs prefixes ranks selections binders];f_equal;first [apply Y.up_parameters_rename|apply O.up_parameters_rename|apply up_rename]. Qed.
Lemma sub_lift X k f:sub (ArithmeticGroundHornSyntax.lifts k f) (lift k X)=lift k (sub f X).
Proof. destruct X;unfold lift,sub,ren,map_settings;cbn [obs prefixes ranks selections binders];f_equal;first [apply Y.up_parameters_subst|apply O.up_parameters_subst|apply ArithmeticGroundHornSyntax.lifted_up]. Qed.
Lemma assign_lift X k f:sub (ArithmeticLocalAssignments.assign k f) (lift k X)=X.
Proof. destruct X;unfold lift,sub,ren,map_settings;cbn [obs prefixes ranks selections binders];f_equal;first [apply Y.parameters_assign|apply O.parameters_assign|apply ArithmeticLocalAssignments.assign_up]. Qed.
Lemma ren_comp X f g:ren g (ren f X)=ren (fun i=>g(f i)) X.
Proof. destruct X;unfold ren,map_settings;cbn [obs prefixes ranks selections binders];rewrite Y.map_parameters_compose,O.map_parameters_compose;f_equal;
 first [apply Y.map_parameters_ext|apply O.map_parameters_ext|apply rename_term_comp];intro x;apply rename_term_comp. Qed.
Lemma ren_shift X f:ren (lift_rename f) (ren S X)=ren S (ren f X).
Proof. rewrite !ren_comp;reflexivity. Qed.
Lemma sub_shift X t:sub (replace_zero t) (ren S X)=X.
Proof. destruct X;unfold sub,ren,map_settings;cbn [obs prefixes ranks selections binders];f_equal;first [apply Y.parameters_inst|apply O.parameters_inst|apply instantiate_shift_term]. Qed.
Definition point X n D t l k a:=Imp (And (Le k n) (ArithmeticSelectedDeclarations.tracks (prefixes X) n D k a)) (sel (obs X) (selections X) n k t l a).
Definition all_selected X n D t l:=ArithmeticBoundedQuantifierBlocks.alls 2 (width (obs X)) (point (lift 2 X) (up 2 n) (up 2 D) (up 2 t) (up 2 l) (Var 1) (Var 0)).
Lemma point_ren X n D t l k a f:rename_formula f (point X n D t l k a)=point (ren f X) (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f l) (rename_term f k) (rename_term f a).
Proof. unfold point,sel;cbn [rename_formula];rewrite ArithmeticSelectedDeclarations.tracks_ren,ArithmeticSelectedStampProgram.selected_rename;reflexivity. Qed.
Lemma point_sub X n D t l k a f:subst_formula f (point X n D t l k a)=point (sub f X) (subst_term f n) (subst_term f D) (subst_term f t) (subst_term f l) (subst_term f k) (subst_term f a).
Proof. unfold point,sel;cbn [subst_formula];rewrite ArithmeticSelectedDeclarations.tracks_sub,ArithmeticSelectedStampProgram.selected_subst;reflexivity. Qed.
Lemma all_ren X n D t l f:rename_formula f (all_selected X n D t l)=all_selected (ren f X) (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f l).
Proof. unfold all_selected;rewrite all_block_rename,point_ren,ren_lift,!up_rename;reflexivity. Qed.
Lemma all_sub X n D t l f:subst_formula f (all_selected X n D t l)=all_selected (sub f X) (subst_term f n) (subst_term f D) (subst_term f t) (subst_term f l).
Proof. unfold all_selected;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,sub_lift,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Definition payload X n D t g l h:=And (ArithmeticRankStampWitness.payload (obs X) (ranks X) n t g l h)
 (And (guard (obs X) (binders X) n t l) (all_selected X n D t l)).
Definition output X n D t g:=ArithmeticBoundedQuantifierBlocks.exists_block 2 (carrier (obs X)) (payload (lift 2 X) (up 2 n) (up 2 D) (up 2 t) (up 2 g) (Var 1) (Var 0)).
Lemma payload_ren X n D t g l h f:rename_formula f (payload X n D t g l h)=payload (ren f X) (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f g) (rename_term f l) (rename_term f h).
Proof. unfold payload,guard;cbn [rename_formula];rewrite ArithmeticRankStampWitness.payload_ren,ArithmeticGuardedStampProgram.guarded_rename,all_ren;reflexivity. Qed.
Lemma payload_sub X n D t g l h f:subst_formula f (payload X n D t g l h)=payload (sub f X) (subst_term f n) (subst_term f D) (subst_term f t) (subst_term f g) (subst_term f l) (subst_term f h).
Proof. unfold payload,guard;cbn [subst_formula];rewrite ArithmeticRankStampWitness.payload_sub,ArithmeticGuardedStampProgram.guarded_subst,all_sub;reflexivity. Qed.
Lemma output_ren X n D t g f:rename_formula f (output X n D t g)=output (ren f X) (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f g).
Proof. unfold output;rewrite block_rename,payload_ren,ren_lift,!up_rename;reflexivity. Qed.
Lemma output_sub X n D t g f:subst_formula f (output X n D t g)=output (sub f X) (subst_term f n) (subst_term f D) (subst_term f t) (subst_term f g).
Proof. unfold output;rewrite ArithmeticGroundHornSyntax.block_subst,payload_sub,sub_lift,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma output_bounded X n D t g:bounded (output X n D t g).
Proof. apply exists_bounded;unfold payload,ArithmeticRankStampWitness.payload,all_selected,point;
 repeat first [apply ArithmeticSelectedDeclarations.tracks_bounded|apply ArithmeticCheckerFacts.fact_bounded|apply alls_bounded|constructor]. Qed.
Definition choose G X n D t l k a (H:derives G (all_selected X n D t l))
 (K:derives G (Le k (width (obs X)))) (A:derives G (Le a (width (obs X)))) (B:derives G (Le k n))
 (T:derives G (ArithmeticSelectedDeclarations.tracks (prefixes X) n D k a)):derives G (sel (obs X) (selections X) n k t l a).
Proof. pose (s:=fun i:nat=>match i with 0=>a|_=>k end).
 pose proof (ArithmeticUniversalBlocks.assigned 2 G _ _ s ltac:(intros [|[|i]] I;first [exact A|exact K|lia]) H) as e.
 rewrite point_sub,assign_lift,!ArithmeticLocalAssignments.assign_up in e;eapply imp_elim;[exact e|apply and_intro;assumption]. Defined.
Definition prove_all G X n D t l
 (go:forall J f,ArithmeticFusedZeroFrameWitnesses.move G J f->forall k a,
 derives J (Le k (width (obs (ren f X))))->derives J (Le a (width (obs (ren f X))))->derives J (Le k (rename_term f n))->
 derives J (ArithmeticSelectedDeclarations.tracks (prefixes (ren f X)) (rename_term f n) (rename_term f D) k a)->
 derives J (sel (obs (ren f X)) (selections (ren f X)) (rename_term f n) k (rename_term f t) (rename_term f l) a)):
 derives G (all_selected X n D t l).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply (go _ (fun i=>2+i) (ArithmeticFusedZeroFrameWitnesses.raised 2 (width (obs X)) G _) (Var 1) (Var 0));
 [apply under;exact (ArithmeticClauseAssignments.variable_bound 2 (width (obs X)) G 1 ltac:(lia))|
 apply under;exact (ArithmeticClauseAssignments.variable_bound 2 (width (obs X)) G 0 ltac:(lia))|eapply and_left;apply here|eapply and_right;apply here]. Defined.
Definition close G X n D t g l h (H:derives G (payload X n D t g l h)):derives G (output X n D t g).
Proof. pose proof (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ H))) as E.
 eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i:nat=>match i with 0=>h|_=>l end)).
 - intros [|[|i]] I;try lia;first [exact (ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 5 E)|exact (ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 3 E)].
 - rewrite payload_sub,assign_lift,!ArithmeticLocalAssignments.assign_up;exact H. Defined.
Definition open_output G X n D t g A (H:derives G (output X n D t g))
 (go:forall J f,ArithmeticFusedZeroFrameWitnesses.move G J f->forall l h,derives J (payload (ren f X) (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f g) l h)->derives J (rename_formula f A)):derives G A.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold raise;eapply (go _ (fun i=>2+i) (ArithmeticFusedZeroFrameWitnesses.raised 2 (carrier (obs X)) G _) (Var 1) (Var 0));apply here. Defined.
End ArithmeticSelectedStampWitness.
Print Assumptions ArithmeticSelectedStampWitness.prove_all.
Print Assumptions ArithmeticSelectedStampWitness.choose.
Print Assumptions ArithmeticSelectedStampWitness.close.
