(** A bounded assertion comparing one greedy observation before and after
    a single substitution whose varying argument develops to a normal term. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticWorkerBodyParallelProgram ArithmeticFusedZeroFrameWitnesses ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticSuperdevelopmentSubstitutionArgument ArithmeticSuperdevelopmentSubstitutionArgumentAction ArithmeticSuperdevelopmentSubstitutionActionSyntax
 ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticParallelPassUniquenessSyntax ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.
Module ArithmeticFusedHigherSweepSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation obs:=ArithmeticParallelPassObservation.obs. Local Abbreviation radius:=ArithmeticParallelPassViewSyntax.radius.
Local Abbreviation old:=ArithmeticSuperdevelopmentSubstitutionActionSyntax.inputs. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Definition left (p:nat->term) j:=p (30+j).
Definition right (p:nat->term) j:=p (38+j).
Definition normal (p:nat->term):=ArithmeticHereditaryNormalSetup.HereditaryNormalParameters (p 46)(p 47)(p 48)(p 49)(p 50)(p 51)(p 52)(p 53).
Definition width (p:nat->term):=Add (p 6)(Add (radius (left p))(radius (right p))).
Definition point p m t u n k x y a b z w:=Imp (old p m t u n k x y a b) (Imp (nf (normal p) n y)
 (Imp (obs (left p)n a z)(Imp (obs (right p)n b w)(Eq z w)))).
Definition row p m t u:=alls 8 (width p) (point (ren (fun i=>8+i) p) (up 8 m)(up 8 t)(up 8 u) (Var 7)(Var 6)(Var 5)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)).
Lemma point_ren p m t u n k x y a b z w f:rename_formula f (point p m t u n k x y a b z w)=point (ren f p)(rn f m)(rn f t)(rn f u)(rn f n)(rn f k)(rn f x)(rn f y)(rn f a)(rn f b)(rn f z)(rn f w).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticSuperdevelopmentSubstitutionActionSyntax.inputs_rename,ArithmeticHereditaryNormalSyntax.normal_rename,!ArithmeticParallelPassObservation.obs_rename;reflexivity. Qed.
Lemma point_sub p m t u n k x y a b z w f:subst_formula f (point p m t u n k x y a b z w)=point (sub f p)(subst_term f m)(subst_term f t)(subst_term f u)(subst_term f n)(subst_term f k)(subst_term f x)(subst_term f y)(subst_term f a)(subst_term f b)(subst_term f z)(subst_term f w).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticSuperdevelopmentSubstitutionActionSyntax.inputs_subst,ArithmeticHereditaryNormalSyntax.normal_subst,!ArithmeticParallelPassObservation.obs_subst;reflexivity. Qed.
Lemma point_ext p q m t u n k x y a b z w (e:forall i,p i=q i):point p m t u n k x y a b z w=point q m t u n k x y a b z w.
Proof.
 unfold point,old,ArithmeticSuperdevelopmentSubstitutionActionSyntax.sc,ArithmeticSuperdevelopmentSubstitutionActionSyntax.raw,ArithmeticSuperdevelopmentSubstitutionArgument.entry,
 ArithmeticSuperdevelopmentSubstitutionArgumentAction.edge,normal,left,right;repeat rewrite e.
 rewrite (ArithmeticParallelPassUniquenessSyntax.obs_ext _ (fun i=>q(30+i)) _ _ _ (fun i=>e(30+i))),
 (ArithmeticParallelPassUniquenessSyntax.obs_ext _ (fun i=>q(38+i)) _ _ _ (fun i=>e(38+i)));reflexivity.
Qed.
Lemma width_ext p q (e:forall i,p i=q i):width p=width q.
Proof. unfold width,radius,left,right;repeat rewrite e;reflexivity. Qed.
Definition claim:motive.
Proof.
 refine (Motive row _ _ _ _).
 - intros;apply alls_bounded;unfold point,old,ArithmeticSuperdevelopmentSubstitutionActionSyntax.sc,ArithmeticSuperdevelopmentSubstitutionActionSyntax.raw,
 ArithmeticSuperdevelopmentSubstitutionArgumentAction.edge;repeat first [apply bounded_imp|apply bounded_and|apply ArithmeticSuperdevelopmentSubstitutionArgument.entry_bounded|
 apply fact_bounded|apply ArithmeticParallelPassObservation.obs_bounded|apply ArithmeticHereditaryNormalSyntax.normal_bounded|constructor].
 - intros p q m t u e;unfold row;rewrite (width_ext p q e);f_equal;apply point_ext;intro i;unfold ren;rewrite e;reflexivity.
 - intros;unfold row;rewrite all_block_rename,point_ren,!up_rename;f_equal;apply point_ext;intro i;apply up_rename.
 - intros;unfold row;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,!lifted_up;f_equal;apply point_ext;intro i;apply lifted_up.
Defined.
Definition build G p m t u (go:forall K f,ArithmeticFusedZeroFrameWitnesses.move G K f->forall n k x y a b z w,
 derives K (old (ren f p)(rn f m)(rn f t)(rn f u)n k x y a b)->derives K (nf (normal (ren f p))n y)->
 derives K (obs (left(ren f p))n a z)->derives K (obs (right(ren f p))n b w)->derives K (Eq z w)):derives G (row p m t u).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro,imp_intro.
 eapply (go _ (fun i=>8+i));[intros X h;apply under,under,under;(eapply ArithmeticFusedZeroFrameWitnesses.raised;exact h)|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
Definition use G p m t u n k x y a b z w (H:derives G (row p m t u))(I:derives G (old p m t u n k x y a b))(N:derives G (nf (normal p)n y))
 (Z:derives G (obs (left p)n a z))(W:derives G (obs (right p)n b w)):derives G (Eq z w).
Proof.
 pose (s:=fun i=>nth i [w;z;b;a;y;x;k;n] Zero).
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ I))))))) as raw.
 pose (l:=and_left _ _ _ raw);pose (r:=and_right _ _ _ raw).
 assert (B:forall i,i<8->derives G (Le (s i)(width p))).
 { intros [|[|[|[|[|[|[|[|i]]]]]]]] bound;try lia;unfold s;cbn [nth];unfold width.
   1,2,8: eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;
      [first [exact (ArithmeticParallelPassViewSyntax.field G (right p)n b w 2 W)|exact (ArithmeticParallelPassViewSyntax.field G (left p)n a z 2 Z)|exact (ArithmeticParallelPassViewSyntax.field G (left p)n a z 0 Z)]|first [apply ArithmeticDigitBounds.extend_left|apply ArithmeticAdditionCancellation.extend_right]].
   all:eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];apply reflects;
     first [exact (field_bound G (p 7)(Succ(p 6)) Substitute [k;y;u;b] 3 r)|exact (field_bound G (p 7)(Succ(p 6)) Substitute [k;x;t;a] 3 l)|
            exact (field_bound G (p 7)(Succ(p 6)) Substitute [k;y;u;b] 1 r)|exact (field_bound G (p 7)(Succ(p 6)) Substitute [k;x;t;a] 1 l)|
            exact (field_bound G (p 7)(Succ(p 6)) Substitute [k;x;t;a] 0 l)]. }
 pose proof (assigned 8 G (width p) _ s B H) as h;rewrite point_sub,!assign_up,(point_ext _ p _ _ _ _ _ _ _ _ _ _ _ (fun i=>assign_up 8 s (p i))) in h.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ h I) N) Z) W).
Defined.
End ArithmeticFusedHigherSweepSyntax.
