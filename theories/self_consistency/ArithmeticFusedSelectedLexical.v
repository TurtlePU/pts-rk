(** Track one original declaration at its de Bruijn level. The local index
    changes under a retained binder; the root depth, root index and
    original grade stay fixed in the pass parameters. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticClauseAssignments ArithmeticCheckerFacts ArithmeticSelectedStampProgram
 ArithmeticUniformStampObservers
 ArithmeticUniformSweepActions ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedLexical.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation sel:=ArithmeticSelectedStampProgram.selected.
Local Abbreviation guards:=ArithmeticUniformStampObservers.guard_size. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Definition fields (p:fs) n t l k:=And (Eq (Add (p 15) k)(Add (p 16) n)) (sel (p 9)(guards p)n k t l (p 17)).
Lemma fields_ext p q n t l k (E:forall i,p i=q i):fields p n t l k=fields q n t l k.
Proof. unfold fields,guards,rank;repeat rewrite E;reflexivity. Qed.
Lemma fields_ren p n t l k f:rename_formula f (fields p n t l k)=fields (ren f p)(rn f n)(rn f t)(rn f l)(rn f k).
Proof. unfold fields;cbn [rename_formula rename_term];rewrite ArithmeticSelectedStampProgram.selected_rename,ArithmeticUniformStampObservers.guard_ren;reflexivity. Qed.
Lemma fields_sub p n t l k f:subst_formula f (fields p n t l k)=fields (sub f p)(st f n)(st f t)(st f l)(st f k).
Proof. unfold fields;cbn [subst_formula subst_term];rewrite ArithmeticSelectedStampProgram.selected_subst,ArithmeticUniformSweepActions.guard_sub;reflexivity. Qed.
Definition position (p:fs) n t l:=exists_block 1 n (fields (ren (fun i=>1+i)p)(up 1 n)(up 1 t)(up 1 l)(Var 0)).
Lemma position_ext p q n t l (E:forall i,p i=q i):position p n t l=position q n t l.
Proof. unfold position;f_equal;apply fields_ext;intros i;unfold ren;rewrite E;reflexivity. Qed.
Lemma position_ren p n t l f:rename_formula f (position p n t l)=position (ren f p)(rn f n)(rn f t)(rn f l).
Proof. unfold position;rewrite ArithmeticBoundedClauseSyntax.block_rename,fields_ren,!up_rename;f_equal;apply fields_ext;intro i;apply up_rename. Qed.
Lemma position_sub p n t l f:subst_formula f (position p n t l)=position (sub f p)(st f n)(st f t)(st f l).
Proof. unfold position;rewrite ArithmeticGroundHornSyntax.block_subst,fields_sub,!lifted_up;f_equal;apply fields_ext;intro i;apply lifted_up. Qed.
Definition pack G p n t l k (bound:derives G (Le k n))(hit:derives G (fields p n t l k)):derives G (position p n t l).
Proof.
 eapply (ArithmeticWitnessAssignments.witnesses G 1 n _ (fun _=>k)).
 - intros [|i] H;[exact bound|lia].
 - rewrite fields_sub,!assign_up,(fields_ext _ p _ _ _ _ (fun i=>assign_up 1 (fun _=>k) (p i)));exact hit.
Defined.
Definition open_position G p n t l Z (pos:derives G (position p n t l))
 (go:forall J f k,mv G J f->derives J (Le k (rn f n))->derives J (fields (ren f p)(rn f n)(rn f t)(rn f l)k)->derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply eliminate;[|exact pos];unfold raise;eapply (go _ (fun i=>1+i)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply under;exact (ArithmeticClauseAssignments.variable_bound 1 n G 0 ltac:(lia))|apply here].
Defined.
Definition tail (p:fs) j:=p (8+j).
Definition begin G p n t l (E:derives G (Eq (p 15)n))(I:derives G (Le (p 16)n))
 (S:derives G (sel (p 9)(guards p)n(p 16)t l(p 17))):derives G (position p n t l).
Proof.
 apply (pack G p n t l (p 16) I);apply and_intro;[|exact S].
 eapply transitivity;[apply addition_left;exact E|apply ArithmeticAdditionOrder.commutative].
Defined.
End ArithmeticFusedSelectedLexical.
Print Assumptions ArithmeticFusedSelectedLexical.begin.
