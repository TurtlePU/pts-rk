(** A bounded comparison of two independent copies at an actual ranked
    occurrence. Copying under a binder increases only the cutoff. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks
 ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStampCopyProgram ArithmeticRankedOccurrenceInduction
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticStampCopyAgreementSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition limit (p:fs):=Add (p 4)(p 8).
Definition cp (p:fs) (second:bool) k t l a:=let V:=if second then p 8 else p 4 in let Z:=if second then p 9 else p 5 in
 ArithmeticStampCopyProgram.copied Z V (p 12) k t l a.
Definition point p t l k a b:=Imp (cp p false k t l a)(Imp (cp p true k t l b)(Eq a b)).
Definition at_code p t l:=alls 3 (limit p)(point (ren (fun j=>3+j) p)(up 3 t)(up 3 l)(Var 2)(Var 1)(Var 0)).
Lemma point_ext p q t l k a b (H:forall i,p i=q i):point p t l k a b=point q t l k a b.
Proof. unfold point,cp;repeat rewrite H;reflexivity. Qed.
Lemma point_ren p t l k a b f:rename_formula f (point p t l k a b)=point (ren f p)(rn f t)(rn f l)(rn f k)(rn f a)(rn f b).
Proof. unfold point,cp;cbn [rename_formula];rewrite !ArithmeticStampCopyProgram.copied_rename;reflexivity. Qed.
Lemma point_sub p t l k a b f:subst_formula f (point p t l k a b)=point (sub f p)(st f t)(st f l)(st f k)(st f a)(st f b).
Proof. unfold point,cp;cbn [subst_formula];rewrite !ArithmeticStampCopyProgram.copied_subst;reflexivity. Qed.
Lemma at_ext p q t l (H:forall i,p i=q i):at_code p t l=at_code q t l.
Proof. unfold at_code,limit;rewrite (H 4),(H 8);f_equal;apply point_ext;intro i;unfold ren;rewrite H;reflexivity. Qed.
Lemma at_ren p t l f:rename_formula f (at_code p t l)=at_code (ren f p)(rn f t)(rn f l).
Proof. unfold at_code;rewrite all_block_rename,point_ren,!ArithmeticBoundedClauseSyntax.up_rename;f_equal;apply point_ext;intro i;apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma at_sub p t l f:subst_formula f (at_code p t l)=at_code (sub f p)(st f t)(st f l).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,!ArithmeticGroundHornSyntax.lifted_up;f_equal;apply point_ext;intro i;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Definition property:ArithmeticRankedOccurrenceInduction.motive.
Proof. refine (ArithmeticRankedOccurrenceInduction.Motive (fun p _ _ t l _ _=>at_code p t l) _ _ _ _).
 - intros;apply alls_bounded,bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|apply bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|constructor]].
 - intros;apply at_ext;assumption. - intros;apply at_ren. - intros;apply at_sub.
Defined.
Definition use G p t l k a b (H:derives G (at_code p t l))(A:derives G (cp p false k t l a))(B:derives G (cp p true k t l b)):derives G (Eq a b).
Proof.
 pose (s:=fun i=>nth i [b;a;k] Zero).
 assert (fits:forall i,i<3->derives G (Le (s i)(limit p))).
 { intros [|[|[|z]]] hi;try lia;unfold s,limit;eapply transitive.
   - apply reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 8)) Context [p 12;k;t;l;b] 4 B).
   - apply ArithmeticDigitBounds.extend_left.
   - apply reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 4)) Context [p 12;k;t;l;a] 4 A).
   - apply ArithmeticAdditionCancellation.extend_right.
   - apply reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 4)) Context [p 12;k;t;l;a] 1 A).
   - apply ArithmeticAdditionCancellation.extend_right. }
 pose proof (assigned 3 G _ _ s fits H) as ok;rewrite point_sub,!assign_up,(point_ext _ p _ _ _ _ _ (fun i=>assign_up 3 s (p i))) in ok.
 exact (imp_elim _ _ _ (imp_elim _ _ _ ok A) B).
Qed.
Definition introduce G p t l (go:forall J f k a b,ext G J f->derives J (cp (ren f p) false k (rn f t)(rn f l) a)->
 derives J (cp (ren f p) true k (rn f t)(rn f l) b)->derives J (Eq a b)):derives G (at_code p t l).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply (go _ (fun i=>3+i)(Var 2)(Var 1)(Var 0));[intros X x;do 2 apply under;exact (push 3 (limit p) G X x)|apply under,here|apply here].
Qed.
End ArithmeticStampCopyAgreementSyntax.
Print Assumptions ArithmeticStampCopyAgreementSyntax.use.
