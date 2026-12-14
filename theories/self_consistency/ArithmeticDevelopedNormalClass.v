(** The part of a query history that cannot fire and return an
    abstraction consists of literal lambdas and terms with a zero redex
    budget. A zero redex budget permits arbitrary type grades. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticClauseFormula ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticWitnessAssignments
 ArithmeticRankedCompactRows ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticUniformStampObservers ArithmeticUniformSweepActions ArithmeticUniformRankedNodes ArithmeticScopeCarrier
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyOffsetEdge ArithmeticLiftedPassStorage ArithmeticLiftedPassConstructors ArithmeticLiftedPassRows ArithmeticLiftedPassInvariant
 ArithmeticDevelopedObservedNode ArithmeticDevelopedNormalObserver ArithmeticDevelopedNormalSupply ArithmeticDevelopedLambdaFlow ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticDevelopedNormalClass.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation cap:=ArithmeticDevelopedNormalObserver.carrier. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation mark:=ArithmeticRankedRedexProgram.fact. Local Abbreviation bank:=ArithmeticDevelopedNormalObserver.observer.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation ent:=ArithmeticRankedRedexCases.entry. Local Abbreviation off:=ArithmeticFusedOccurrenceCopyOffsetEdge.edge.
Definition row V Z n t l g h:=mark Z V Zero n t l g h.
Definition normal V Z n t l:=exists_block 2 V(row(up 2 V)(up 2 Z)(up 2 n)(up 2 t)(up 2 l)(Var 1)(Var 0)).
Definition included V Z n t l:=Or(shape true t)(normal V Z n t l).
Lemma normal_ren V Z n t l f:rename_formula f(normal V Z n t l)=normal(rn f V)(rn f Z)(rn f n)(rn f t)(rn f l).
Proof. unfold normal,row;rewrite block_rename,ArithmeticRankedRedexProgram.fact_rename,!up_rename;reflexivity. Qed.
Lemma normal_sub V Z n t l f:subst_formula f(normal V Z n t l)=normal(st f V)(st f Z)(st f n)(st f t)(st f l).
Proof. unfold normal,row;rewrite block_subst,ArithmeticRankedRedexProgram.fact_subst,!lifted_up;reflexivity. Qed.
Lemma inc_ren V Z n t l f:rename_formula f(included V Z n t l)=included(rn f V)(rn f Z)(rn f n)(rn f t)(rn f l).
Proof. unfold included;cbn [rename_formula];rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren,normal_ren;reflexivity. Qed.
Lemma inc_sub V Z n t l f:subst_formula f(included V Z n t l)=included(st f V)(st f Z)(st f n)(st f t)(st f l).
Proof. unfold included;cbn [subst_formula];rewrite ArithmeticFusedOccurrenceCopyHead.shape_sub,normal_sub;reflexivity. Qed.
Lemma inc_bounded V Z n t l:bounded(included V Z n t l).
Proof. apply bounded_or;[apply exists_bounded,bounded_eq|apply exists_bounded,ArithmeticCheckerFacts.fact_bounded]. Qed.
Definition pack G V Z n t l g h(E:derives G(row V Z n t l g h)):derives G(normal V Z n t l).
Proof. pose(s:=fun k=>nth k[h;g]Zero). pose(P:=fun k=>nth k[V;Z;Zero;Zero]Zero).
 eapply(ArithmeticWitnessAssignments.witnesses G 2 V _ s);[intros [|[|k]] B;first[exact(ArithmeticRankedCompactRows.field G P Zero n t l g h 5 E)|exact(ArithmeticRankedCompactRows.field G P Zero n t l g h 4 E)|lia]|].
 unfold row;rewrite ArithmeticRankedRedexProgram.fact_subst,!assign_up;exact E.
Defined.
Definition open_normal G V Z n t l X(E:derives G(normal V Z n t l))
 (go:forall J f g h,ext G J f->derives J(row(rn f V)(rn f Z)(rn f n)(rn f t)(rn f l)g h)->derives J(rename_formula f X)):derives G X.
Proof. eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2);[|exact E];unfold raise;eapply(go _ (fun k=>2+k)(Var 1)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Defined.
Lemma transfer G V Z n t l m u a(N:derives G(Eq m n))(T:derives G(Eq u t))(L:derives G(Eq a l))(R:derives G(normal V Z n t l)):derives G(normal V Z m u a).
Proof.
 pose(cast:=eq_subst G n m(normal(shift_term V)(shift_term Z)(Var 0)(shift_term t)(shift_term l))(symmetry _ _ _ N)).
 pose(cast0:=eq_subst G t u(normal(shift_term V)(shift_term Z)(shift_term m)(Var 0)(shift_term l))(symmetry _ _ _ T)).
 pose(cast1:=eq_subst G l a(normal(shift_term V)(shift_term Z)(shift_term m)(shift_term u)(Var 0))(symmetry _ _ _ L)).
 unfold inst in cast,cast0,cast1;rewrite !normal_sub in cast,cast0,cast1;cbn [subst_term]in cast,cast0,cast1;rewrite !instantiate_shift_term in cast,cast0,cast1;exact(cast1(cast0(cast R))).
Defined.
Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready. Local Abbreviation swept:=ArithmeticLiftedPassRows.edge.
Local Ltac lift m H law:=let v:=fresh in pose proof(m _ H)as v;rewrite law in v;exact v.
Definition fixed G p q R Z Y U T n t l m u a (b:bank G p R Z Y U T)(M:derives G(ready p q))(E:derives G(swept p m t l u a))(N:derives G(normal(cap p)Z n t l)):derives G(And(Eq u t)(Eq a l)).
Proof.
 eapply(open_normal G(cap p)Z n t l _ N);intros J f g h mv before.
 rewrite ArithmeticDevelopedNormalSupply.carrier_ren in before.
 pose proof(mv _ M)as m0;rewrite ArithmeticLiftedPassStorage.ready_ren in m0.
 eapply(ArithmeticDevelopedNormalObserver.stable J(ren f p)(rn f R)(rn f Z)(rn f Y)(rn f U)(rn f T)(rn f n)(rn f t)(rn f l)g h(rn f m)(rn f u)(rn f a)
 (ArithmeticDevelopedNormalSupply.lift _ _ _ _ _ _ _ _ _ mv b)before (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ m0)))).
 lift mv E ArithmeticLiftedPassInvariant.graph_ren.
Qed.
Definition sweep G p q R Z Y U T n t l u a (b:bank G p R Z Y U T)(M:derives G(ready p q))(E:derives G(swept p n t l u a))(N:derives G(included(cap p)Z n t l)):derives G(included(cap p)Z n u a).
Proof.
 eapply or_elim;[exact N|apply or_left;eapply ArithmeticDevelopedLambdaFlow.sweep;[apply under;do 3 eapply and_right;exact M|apply under;exact E|apply here]|].
 pose(H:=normal(cap p)Z n t l). pose(J:=H::G).
 assert(b0:bank J p R Z Y U T)by(destruct b;constructor;apply under;assumption).
 pose(eq:=fixed J p q R Z Y U T n t l n u a b0(under _ _ _ M)(under _ _ _ E)(here G H)).
 apply or_right;eapply transfer;[apply eq_reflexivity|exact(and_left _ _ _ eq)|exact(and_right _ _ _ eq)|apply here].
Qed.
Definition shift_entry G p R Z Y U T n t l k amount m u d a h (b:bank G p R Z Y U T)(M:derives G(ArithmeticUniformStampObservers.models p))(E:derives G(off p k amount t u))
 (D:derives G(ent(pars p)d m u l a h))(N:derives G(included(cap p)Z n t l)):derives G(included(cap p)Z m u l).
Proof.
 eapply or_elim;[exact N|apply or_left|apply or_right].
 - pose(op:=ArithmeticFusedOccurrenceCopyOffsetEdge.read G p k amount t u Y U(ArithmeticDevelopedNormalObserver.raw_bound _ _ _ _ _ _ _ b)(ArithmeticDevelopedNormalObserver.offset_bound _ _ _ _ _ _ _ b)
 (ArithmeticDevelopedNormalObserver.offset_raw _ _ _ _ _ _ _ b)(ArithmeticDevelopedNormalObserver.offsets _ _ _ _ _ _ _ b)E).
   eapply ArithmeticDevelopedLambdaFlow.offset;[apply under;exact(ArithmeticDevelopedNormalObserver.offsets _ _ _ _ _ _ _ b)|apply under;exact op|apply here].
 - eapply(open_normal _ (cap p)Z n t l);[apply here|];intros J f g hf more before.
   pose(mv:=fun X (v:derives G X)=>more X(under _ _ _ v)).
   rewrite normal_ren,ArithmeticDevelopedNormalSupply.carrier_ren;rewrite ArithmeticDevelopedNormalSupply.carrier_ren in before.
   eapply(pack J _ _ _ _ _ g hf);eapply(ArithmeticDevelopedNormalObserver.offset J(ren f p)(rn f R)(rn f Z)(rn f Y)(rn f U)(rn f T)(rn f n)(rn f t)(rn f l)g hf(rn f k)(rn f amount)(rn f m)(rn f u)(rn f d)(rn f a)(rn f h)
 (ArithmeticDevelopedNormalSupply.lift _ _ _ _ _ _ _ _ _ mv b));[lift mv M ArithmeticUniformStampObservers.models_ren|exact before|lift mv E ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren|].
   pose proof(mv (ArithmeticDevelopedObservedNode.atom0 p m u l d a h) D)as rd;rewrite ArithmeticDevelopedObservedNode.atom_ren in rd;exact rd.
Qed.
Theorem shift G p R Z Y U T n t l k amount m u (b:bank G p R Z Y U T)(M:derives G(ArithmeticUniformStampObservers.models p))(E:derives G(off p k amount t u))
 (D:derives G(ArithmeticDevelopedObservedNode.now p m u l))(N:derives G(included(cap p)Z n t l)):derives G(included(cap p)Z m u l).
Proof.
 eapply(ArithmeticDevelopedObservedNode.open_node G p m u l _ D);intros J f d a h mv rd;rewrite inc_ren,ArithmeticDevelopedNormalSupply.carrier_ren.
 eapply(shift_entry J(ren f p)(rn f R)(rn f Z)(rn f Y)(rn f U)(rn f T)(rn f n)(rn f t)(rn f l)(rn f k)(rn f amount)(rn f m)(rn f u)d a h
 (ArithmeticDevelopedNormalSupply.lift _ _ _ _ _ _ _ _ _ mv b));[lift mv M ArithmeticUniformStampObservers.models_ren|lift mv E ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren|exact rd|].
 pose proof(mv _ N)as v;rewrite inc_ren,ArithmeticDevelopedNormalSupply.carrier_ren in v;exact v.
Qed.
Theorem changed_head G p q R Z Y U T n t l u a (b:bank G p R Z Y U T)(M:derives G(ready p q))(E:derives G(swept p n t l u a))(src:derives G(Not(shape true t)))(dst:derives G(shape true u)):
 derives G(Not(included(cap p)Z n t l)).
Proof.
 apply imp_intro;eapply or_elim;[apply here|eapply imp_elim;[do 2 apply under;exact src|apply here]|].
 match goal with |-derives ?J _=>assert(b0:bank J p R Z Y U T)by(destruct b;constructor;do 2 apply under;assumption);
 pose(eq:=fixed J p q R Z Y U T n t l n u a b0(under _ _ _ (under _ _ _ M))(under _ _ _ (under _ _ _ E))(here _ _));
 pose(cast:=eq_subst J u t(shape true(Var 0))(and_left _ _ _ eq))end.
 unfold inst in cast;rewrite !ArithmeticFusedOccurrenceCopyHead.shape_sub in cast.
 eapply imp_elim;[do 2 apply under;exact src|apply cast;do 2 apply under;exact dst].
Qed.
End ArithmeticDevelopedNormalClass.
Print Assumptions ArithmeticDevelopedNormalClass.pack.
Print Assumptions ArithmeticDevelopedNormalClass.shift.
Print Assumptions ArithmeticDevelopedNormalClass.changed_head.
