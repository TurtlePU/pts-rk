(** A finite certificate for every descendant of one physical occurrence.
    Table members carry the unary source facts and the two precisely
    stamped child members, with the context increment under a binder. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments
 ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation ArithmeticFiniteFixedPoint
 ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticBoundedHornOperator ArithmeticHornOperatorActions ArithmeticHornModelSubstitution
 ArithmeticHornInstanceSyntax ArithmeticLeastModelSubstitution ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticTreeCodes ArithmeticStructuralCallBounds
 ArithmeticArgumentPruning ArithmeticTypedVariable ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticRankedRedexProgram
 ArithmeticUniformStampObservers ArithmeticUniformSweepActions ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyOffers
 ArithmeticFusedOccurrenceCopyMotive ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticFusedOccurrenceCopyTree.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveActions.ArithmeticPositiveActions ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation local:=ArithmeticFusedOccurrenceCopyMotive.local.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation appmark:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation member:=ArithmeticFiniteComprehension.member. Local Abbreviation least:=ArithmeticPositiveClosureSyntax.least. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition key n t l:=pair_term n(pair_term t l).
Definition size p:=key (rank p)(rank p)(rank p).
Definition row p Z n t l:=And(Le(Succ(key n t l))(Succ(size p)))(member Z(key n t l)).
Definition leaf (s:fs):=Or(Eq(s 1)(unary TVar(s 3)))(Eq(s 1)(unary TSort(s 3))).
Definition application (s:fs):=And(Eq(s 1)(binary TApp(s 3)(s 4)))(Eq(s 2)(appmark(s 7)(s 5)(s 6))).
Definition binder (s:fs):=And(Or(Eq(s 1)(binary TLam(s 3)(s 4)))(Eq(s 1)(binary TPi(s 3)(s 4))))(Eq(s 2)(bind(s 7)(s 8)(s 5)(s 6))).
Definition children (b:bool) (s:fs):=Both (Reference(key(s 0)(s 3)(s 5)))(Reference(key (if b then Succ(s 0) else s 0)(s 4)(s 6))).
Definition body Q (p:fs) k (s:fs):=Both (Guard(And(Eq k(key(s 0)(s 1)(s 2)))(local Q p(s 0)(s 1)(s 2))))
 (Either (Guard(leaf s))(Either (Both(Guard(application s))(children false s))(Both(Guard(binder s))(children true s)))).
Definition relation Q p k:=witnesses 9 (rank p)(body Q(ren(fun i=>9+i)p)(up 9 k)Var).
Definition operator Q p:=relation Q(ren S p)(Var 0).
Definition model Q p Z:=least(operator Q p)Z(Succ(size p)).
Definition point Q p k Z s:=formula_of (body Q p k s) Z (Succ(size p)).
Lemma key_ren n t l f:rn f(key n t l)=key(rn f n)(rn f t)(rn f l).
Proof. unfold key;rewrite !pair_rename;reflexivity. Qed.
Lemma key_sub n t l f:st f(key n t l)=key(st f n)(st f t)(st f l).
Proof. unfold key;rewrite !pair_subst;reflexivity. Qed.
Lemma size_ren p f:rn f(size p)=size(ren f p).
Proof. unfold size;rewrite key_ren,ArithmeticUniformStampObservers.rank_ren;reflexivity. Qed.
Lemma size_sub p f:st f(size p)=size(sub f p).
Proof. unfold size;rewrite key_sub,ArithmeticUniformSweepActions.rank_sub;reflexivity. Qed.
Lemma row_ren p Z n t l f:rename_formula f(row p Z n t l)=row(ren f p)(rn f Z)(rn f n)(rn f t)(rn f l).
Proof. unfold row;cbn [rename_formula rename_term];rewrite ArithmeticFiniteSetActions.member_rename,!key_ren,size_ren;reflexivity. Qed.
Lemma row_sub p Z n t l f:subst_formula f(row p Z n t l)=row(sub f p)(st f Z)(st f n)(st f t)(st f l).
Proof. unfold row;cbn [subst_formula subst_term];rewrite ArithmeticFiniteSetActions.member_subst,!key_sub,size_sub;reflexivity. Qed.
Lemma local_ren Q p n t l f:rename_formula f(local Q p n t l)=local Q(ren f p)(rn f n)(rn f t)(rn f l).
Proof. unfold local,ArithmeticFusedOccurrenceCopyMotive.answers;cbn [rename_formula];rewrite ArithmeticFusedOccurrenceCopyOffers.offers_ren,!ArithmeticFusedOccurrenceCopyRequests.responds_ren;reflexivity. Qed.
Lemma local_sub Q p n t l f:subst_formula f(local Q p n t l)=local Q(sub f p)(st f n)(st f t)(st f l).
Proof. unfold local,ArithmeticFusedOccurrenceCopyMotive.answers;cbn [subst_formula];rewrite ArithmeticFusedOccurrenceCopyOffers.offers_sub,!ArithmeticFusedOccurrenceCopyRequests.responds_sub;reflexivity. Qed.
Lemma body_ext Q p q k s v (E:forall i,p i=q i)(H:forall i,i<9->s i=v i):body Q p k s=body Q q k v.
Proof. unfold body,leaf,application,binder,children;repeat rewrite H by lia;rewrite (ArithmeticFusedOccurrenceCopyMotive.local_ext _ _ q _ _ _ E);reflexivity. Qed.
Lemma body_ren Q p k s f:rename f (body Q p k s)=body Q (ren f p)(rn f k)(ren f s).
Proof. unfold body,leaf,application,binder,children,bind,appmark;cbn [rename rename_formula rename_term];rewrite !key_ren,local_ren,!ArithmeticArgumentPruning.unary_rename,!ArithmeticBinaryConstructors.binary_rename,!pair_rename;reflexivity. Qed.
Lemma body_sub Q p k s f:substitute f(body Q p k s)=body Q(sub f p)(st f k)(sub f s).
Proof. unfold body,leaf,application,binder,children,bind,appmark;cbn [substitute subst_formula subst_term];rewrite !key_sub,local_sub,!ArithmeticTypedVariable.unary_subst,!ArithmeticContextInsertionSyntax.binary_subst,!pair_subst;reflexivity. Qed.
Lemma relation_ext Q p q k (E:forall j,p j=q j):relation Q p k=relation Q q k.
Proof. unfold relation;assert (er:rank p=rank q) by (unfold rank;repeat rewrite E;reflexivity);rewrite er;f_equal;apply body_ext;[intro i;unfold ren;rewrite E;reflexivity|reflexivity]. Qed.
Lemma relation_ren Q p k f:rename f(relation Q p k)=relation Q(ren f p)(rn f k).
Proof. unfold relation;rewrite ArithmeticHornOperatorActions.witnesses_rename,body_ren,up_rename,ArithmeticUniformStampObservers.rank_ren;f_equal;apply body_ext;[intro i;apply up_rename|intros i I;unfold ren;cbn [rename_term];rewrite ArithmeticClauseRenaming.lift_many_before by exact I;reflexivity]. Qed.
Lemma relation_sub Q p k f:substitute f(relation Q p k)=relation Q(sub f p)(st f k).
Proof. unfold relation;rewrite ArithmeticHornModelSubstitution.witnesses_subst,body_sub,lifted_up,ArithmeticUniformSweepActions.rank_sub;f_equal;apply body_ext;[intro i;apply lifted_up|intros i I;apply lifts_before;exact I]. Qed.
Lemma operator_ren Q p f:rename (lift_rename f)(operator Q p)=operator Q(ren f p).
Proof. unfold operator;rewrite relation_ren;apply relation_ext;intro i;apply ArithmeticFormulaActions.rename_shift. Qed.
Lemma operator_inst Q p k:substitute(replace_zero k)(operator Q p)=relation Q p k.
Proof. unfold operator;rewrite relation_sub;apply relation_ext;intro i;apply instantiate_shift_term. Qed.
Lemma bound Q p:bounded_expression(operator Q p).
Proof. apply witnesses_bounded;unfold body,leaf,application,binder,children,local,ArithmeticFusedOccurrenceCopyMotive.answers;repeat first[apply ArithmeticFusedOccurrenceCopyOffers.offers_bounded|apply ArithmeticFusedOccurrenceCopyRequests.responds_bounded|constructor]. Qed.
Lemma model_ren Q p Z f:rename_formula f(model Q p Z)=model Q(ren f p)(rn f Z).
Proof. unfold model;rewrite ArithmeticPositiveClosureSyntax.least_rename,operator_ren;cbn [rename_term];rewrite size_ren;reflexivity. Qed.
Theorem fresh G Q p:derives G(BEx(ArithmeticFiniteSetActions.capacity(Succ(size p)))(model Q(ren S p)(Var 0))).
Proof.
 pose proof (ArithmeticFiniteLeastRelation.construct_least G (operator Q p)(Succ(size p))(bound Q p)) as H.
 unfold ArithmeticPositiveActions.insert in H;rewrite operator_ren in H;unfold shift_term in H;cbn [rename_term] in H;rewrite size_ren in H;exact H.
Qed.
Lemma point_ext Q p q k Z s v (E:forall i,p i=q i)(H:forall i,i<9->s i=v i):point Q p k Z s=point Q q k Z v.
Proof. unfold point;rewrite (body_ext _ _ q _ _ v E H);unfold size,rank;repeat rewrite E;reflexivity. Qed.
Lemma point_sub Q p k Z s f:subst_formula f(point Q p k Z s)=point Q(sub f p)(st f k)(st f Z)(sub f s).
Proof. unfold point;rewrite formula_subst,body_sub;cbn [subst_term];rewrite size_sub;reflexivity. Qed.
Lemma unfold_relation Q p k Z:formula_of(relation Q p k)Z(Succ(size p))=exists_block 9 (rank p)(point Q(ren(fun i=>9+i)p)(up 9 k)(up 9 Z)Var).
Proof. unfold relation;rewrite ArithmeticHornInstanceSyntax.witnesses_formula;unfold point;rewrite <-size_ren;reflexivity. Qed.
Definition install G Q p Z n t l s (M:derives G(model Q p Z))(B:derives G(Le(key n t l)(size p)))
 (rooms:forall j,j<9->derives G(Le(s j)(rank p)))(P:derives G(point Q p(key n t l)Z s)):derives G(row p Z n t l).
Proof.
 apply and_intro;[apply ArithmeticSuccessorDeductions.successor_monotone;exact B|].
 eapply imp_elim;[eapply (ArithmeticPositiveClosureSyntax.use_closed G(operator Q p));[eapply ArithmeticFiniteLeastRelation.least_closed;exact M|apply ArithmeticSuccessorDeductions.successor_monotone;exact B]|].
 rewrite operator_inst,unfold_relation;eapply (ArithmeticWitnessAssignments.witnesses G 9(rank p)_ s rooms).
 rewrite point_sub,!assign_up,(point_ext Q _ p _ _ _ s);[exact P|intro j;apply assign_up|intros j H;apply assign_before;exact H].
Defined.
Theorem open_row G Q p Z n t l X (M:derives G(model Q p Z))(E:derives G(row p Z n t l))
 (go:forall K f s,ext G K f->derives K(point Q(ren f p)(rn f(key n t l))(rn f Z)s)->derives K(rename_formula f X)):derives G X.
Proof.
 pose (I:=ArithmeticFiniteFixedPoint.reverse G (operator Q p)Z(Succ(size p))(bound Q p)M).
 pose proof (ArithmeticFiniteFixedPoint.use_image G(operator Q p)Z Z(Succ(size p))(key n t l)I (and_left _ _ _ E)) as eq.
 pose proof (ArithmeticLogicalDeductions.forward _ _ _ eq (and_right _ _ _ E)) as value.
 unfold inst,ArithmeticFiniteFixedPoint.image in value;rewrite formula_subst,operator_inst,!instantiate_shift_term,unfold_relation in value.
 eapply eliminate;[|exact value];unfold ArithmeticQuantifierBlocks.raise;eapply (go _ (fun i=>9+i)Var);[apply ArithmeticSourceModelWitnesses.under_block|apply here].
Qed.
End ArithmeticFusedOccurrenceCopyTree.
Print Assumptions ArithmeticFusedOccurrenceCopyTree.fresh.
Print Assumptions ArithmeticFusedOccurrenceCopyTree.open_row.
