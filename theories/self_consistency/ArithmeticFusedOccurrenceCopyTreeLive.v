(** Bounded storage of the physical descendant certificate, including
    its actual finite model. A child reuses that model. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticClauseAssignments ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticFiniteSetActions ArithmeticPositiveClosureSyntax
 ArithmeticPositiveActions ArithmeticLeastModelSubstitution ArithmeticDigitSubstitution ArithmeticBoundedDigits ArithmeticUniformStampObservers ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticFiniteLeastRelation ArithmeticPositiveMonotonicity ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyTree
 ArithmeticFusedOccurrenceCopyTreeView ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyTreeLive.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation size:=ArithmeticFusedOccurrenceCopyTree.size. Local Abbreviation row:=ArithmeticFusedOccurrenceCopyTree.row.
Local Abbreviation model:=ArithmeticFusedOccurrenceCopyTree.model. Local Abbreviation operator:=ArithmeticFusedOccurrenceCopyTree.operator.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation tag:=ArithmeticFusedOccurrenceCopyTreeView.tag.
Local Abbreviation mark:=ArithmeticFusedOccurrenceCopyTreeView.mark. Local Abbreviation next:=ArithmeticFusedOccurrenceCopyTreeView.next.
Definition cap p:=ArithmeticFiniteSetActions.capacity(Succ(size p)).
Definition stored Q p n t l Z:=And(model Q p Z)(row p Z n t l).
Definition good Q p n t l:=exists_block 1 (cap p)(stored Q(ren(fun i=>1+i)p)(up 1 n)(up 1 t)(up 1 l)(Var 0)).
Lemma cap_ren p f:rn f(cap p)=cap(ren f p).
Proof. unfold cap,ArithmeticFiniteSetActions.capacity;cbn [rename_term];rewrite ArithmeticFusedOccurrenceCopyTree.size_ren;reflexivity. Qed.
Lemma cap_sub p f:st f(cap p)=cap(sub f p).
Proof. unfold cap,ArithmeticFiniteSetActions.capacity;cbn [subst_term];rewrite ArithmeticFusedOccurrenceCopyTree.size_sub;reflexivity. Qed.
Lemma size_ext p q (H:forall i,p i=q i):size p=size q.
Proof. unfold size,ArithmeticUniformStampObservers.rank_size;repeat rewrite H;reflexivity. Qed.
Lemma stored_ext Q p q n t l Z (H:forall i,p i=q i):stored Q p n t l Z=stored Q q n t l Z.
Proof. unfold stored,model,row,operator;rewrite (size_ext _ _ H),(ArithmeticFusedOccurrenceCopyTree.relation_ext _ _ (ren S q) _);[reflexivity|intro i;unfold ren;rewrite H;reflexivity]. Qed.
Lemma stored_ren Q p n t l Z f:rename_formula f(stored Q p n t l Z)=stored Q(ren f p)(rn f n)(rn f t)(rn f l)(rn f Z).
Proof. unfold stored;cbn [rename_formula];rewrite ArithmeticFusedOccurrenceCopyTree.model_ren,ArithmeticFusedOccurrenceCopyTree.row_ren;reflexivity. Qed.
Lemma model_sub Q p Z f:subst_formula f(model Q p Z)=model Q(sub f p)(st f Z).
Proof.
 unfold model;rewrite ArithmeticLeastModelSubstitution.least_subst;cbn [subst_term];rewrite ArithmeticFusedOccurrenceCopyTree.size_sub.
 f_equal;unfold operator;rewrite ArithmeticFusedOccurrenceCopyTree.relation_sub;apply ArithmeticFusedOccurrenceCopyTree.relation_ext;intro i;apply ArithmeticDigitSubstitution.lift_shift.
Qed.
Lemma stored_sub Q p n t l Z f:subst_formula f(stored Q p n t l Z)=stored Q(sub f p)(st f n)(st f t)(st f l)(st f Z).
Proof. unfold stored;cbn [subst_formula];rewrite model_sub,ArithmeticFusedOccurrenceCopyTree.row_sub;reflexivity. Qed.
Lemma good_ren Q p n t l f:rename_formula f(good Q p n t l)=good Q(ren f p)(rn f n)(rn f t)(rn f l).
Proof. unfold good;rewrite block_rename,stored_ren,!up_rename,cap_ren;f_equal;apply stored_ext;intro i;apply up_rename. Qed.
Lemma good_sub Q p n t l f:subst_formula f(good Q p n t l)=good Q(sub f p)(st f n)(st f t)(st f l).
Proof. unfold good;rewrite ArithmeticGroundHornSyntax.block_subst,stored_sub,!lifted_up,cap_sub;f_equal;apply stored_ext;intro i;apply lifted_up. Qed.
Lemma good_ext Q p q n t l (H:forall i,p i=q i):good Q p n t l=good Q q n t l.
Proof. unfold good,cap;rewrite (size_ext _ _ H);f_equal;apply stored_ext;intro i;unfold ren;rewrite H;reflexivity. Qed.
Lemma good_bounded Q p n t l:bounded(good Q p n t l).
Proof. apply exists_bounded,bounded_and;[apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticFusedOccurrenceCopyTree.bound|apply bounded_and;[apply bounded_le|apply ArithmeticBoundedDigits.digit_bounded]]. Qed.
Definition pack G Q p n t l Z (B:derives G(Le Z(cap p)))(M:derives G(model Q p Z))(R:derives G(row p Z n t l)):derives G(good Q p n t l).
Proof.
 eapply (ArithmeticWitnessAssignments.witnesses G 1 (cap p)_ (fun _=>Z));[intros;exact B|].
 rewrite stored_sub,!assign_up,(stored_ext Q _ p _ _ _ _ (fun i=>assign_up 1 (fun _=>Z)(p i)));apply and_intro;[exact M|exact R].
Defined.
Definition open_good G Q p n t l X (H:derives G(good Q p n t l))
 (go:forall K f Z,ext G K f->derives K(Le Z(cap(ren f p)))->derives K(model Q(ren f p)Z)->
 derives K(row (ren f p)Z(rn f n)(rn f t)(rn f l))->derives K(rename_formula f X)):derives G X.
Proof.
 eapply eliminate;[|exact H];unfold raise;eapply (go _ (fun i=>1+i)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block| |eapply and_left;apply here|eapply and_right;apply here].
 rewrite <-cap_ren;apply under;apply ArithmeticClauseAssignments.variable_bound;cbn;lia.
Defined.
Theorem origin G Q p n t l (H:derives G(good Q p n t l)):derives G(ArithmeticFusedOccurrenceCopyMotive.local Q p n t l).
Proof. eapply open_good;[exact H|];intros K f Z mv B M R;rewrite ArithmeticFusedOccurrenceCopyTree.local_ren;eapply ArithmeticFusedOccurrenceCopyTreeView.origin;[exact M|exact R]. Qed.
Theorem children G Q p bindp lam n x y l r g i (H:derives G(good Q p n (binary(tag bindp lam)x y)(mark bindp g i l r))):
 derives G(And(good Q p n x l)(good Q p(next bindp n)y r)).
Proof.
 eapply open_good;[exact H|];intros K f Z mv B M R;cbn [rename_formula];rewrite !good_ren.
 rewrite ArithmeticBinaryConstructors.binary_rename in R.
 assert (em:rn f(mark bindp g i l r)=mark bindp(rn f g)(rn f i)(rn f l)(rn f r)) by (destruct bindp;unfold mark,ArithmeticRankedRedexProgram.binder_stamp,ArithmeticRankedRedexProgram.app_stamp;rewrite !ArithmeticCallSyntax.pair_rename;reflexivity).
 rewrite em in R;pose (kids:=ArithmeticFusedOccurrenceCopyTreeView.children K Q(ren f p)Z bindp lam (rn f n)(rn f x)(rn f y)(rn f l)(rn f r)(rn f g)(rn f i)M R).
 apply and_intro;[eapply pack;[exact B|exact M|eapply and_left;exact kids]|eapply pack;[exact B|exact M|destruct bindp;eapply and_right;exact kids]].
Qed.
Definition change G Q p n t l N T L (en:derives G(Eq n N))(et:derives G(Eq t T))(el:derives G(Eq l L))
 (H:derives G(good Q p n t l)):derives G(good Q p N T L).
Proof.
 eapply open_good;[exact H|];intros K f Z mv B M R;rewrite good_ren;eapply pack;[exact B|exact M|].
 eapply ArithmeticFusedOccurrenceCopyTreeView.change;[exact(mv _ en)|exact(mv _ et)|exact(mv _ el)|exact R].
Defined.
Definition in_model G Q p Z n t l (B:derives G(Le Z(cap p)))(M:derives G(model Q p Z))
 (H:derives G(good Q p n t l)):derives G(row p Z n t l).
Proof.
 eapply open_good;[exact H|];intros K f C mv inc least member;rewrite ArithmeticFusedOccurrenceCopyTree.row_ren.
 pose proof (mv _ B) as room;cbn [rename_formula] in room;rewrite cap_ren in room.
 pose proof (mv _ M) as fixed;rewrite ArithmeticFusedOccurrenceCopyTree.model_ren in fixed.
 apply and_intro;[eapply and_left;exact member|].
 eapply ArithmeticPositiveMonotonicity.use_included;[|eapply and_left;exact member|eapply and_right;exact member].
 eapply ArithmeticFiniteLeastRelation.below_included;[exact least|exact room|eapply ArithmeticFiniteLeastRelation.least_closed;exact fixed].
Defined.
Definition fresh G Q p X
 (go:forall K f Z,ext G K f->derives K(Le Z(cap(ren f p)))->derives K(model Q(ren f p)Z)->derives K(rename_formula f X)):derives G X.
Proof.
 eapply (eliminate 1 (cap p) G (model Q(ren S p)(Var 0)));[|exact (ArithmeticFusedOccurrenceCopyTree.fresh G Q p)].
 unfold raise;eapply (go _ (fun j=>1+j)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block| |apply here].
 rewrite <-cap_ren;apply under;apply ArithmeticClauseAssignments.variable_bound;cbn;lia.
Defined.
End ArithmeticFusedOccurrenceCopyTreeLive.
Print Assumptions ArithmeticFusedOccurrenceCopyTreeLive.children.
