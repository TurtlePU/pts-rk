(** Invert the synchronized typed decoration at an actual retained
    constructor. The same declared source and physical observer are
    used for both descendants and for the application price. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticPairDeductions ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction
 ArithmeticRankStampWitness ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedStampViews
 ArithmeticFusedSelectedTypedMarkView ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedIndexedBasis ArithmeticFusedSelectedIndexedActivation ArithmeticFusedSelectedIndexedApplication
 ArithmeticFusedSelectedIndexedBinder ArithmeticFusedSelectedQueryTable ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedOperandLookup ArithmeticFusedOccurrenceCopyRequests
 ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticOffsetSubstitutionSetup ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedIndexedRetained.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation ent:=ArithmeticRankedRedexCases.entry. Local Abbreviation rank X:=(ArithmeticRankStampWitness.entry(obs X)(ranks X)).
Local Abbreviation Q:=(ArithmeticFusedOccurrenceCopyShiftQuery.motive ArithmeticFusedSelectedOperandLookup.motive). Local Abbreviation req:=(ArithmeticFusedOccurrenceCopyRequests.key Q true).
Local Abbreviation input:=ArithmeticFusedSelectedIndexedActivation.contents. Local Abbreviation state:=ArithmeticFusedSelectedIndexedBasis.basis.
Local Abbreviation join:=ArithmeticFusedSelectedIndexedApplication.combined. Local Abbreviation kids:=ArithmeticFusedSelectedIndexedBinder.outputs. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation active:=ArithmeticFusedSelectedIndexedActivation.entry. Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi).
Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation tag:=ArithmeticSelectedStampViews.btag.
Lemma active_ren A V n t l f:rename_formula f(active A V n t l)=active(rn f A)(rn f V)(rn f n)(rn f t)(rn f l).
Proof. unfold active,ArithmeticFusedSelectedIndexedActivation.active;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma join_ren A X w p n u l t r i j f:rename_formula f(join A X w p n u l t r i j)=join(rn f A)(ren f X)(rr f w)(rr f p)(rn f n)(rn f u)(rn f l)(rn f t)(rn f r)(rn f i)(rn f j).
Proof. unfold join;cbn[rename_formula];rewrite !active_ren,ArithmeticFusedSelectedQueryTable.cap_ren;f_equal;apply ArithmeticRankedOccurrenceInduction.test_rename. Qed.
Theorem application G X Z P w p A B h0 rootT N E b c n x fn a l y z ly lz j T g h d fg fh i flag
 (H:state G X Z P w p A B h0 rootT)(S:derives G(input X Z P w N E b c n x(app fn a)l(app y z)(stamp j ly lz)T g h))
 (op:derives G(ent(pars p)d n y ly fg fh))(arg:derives G(ent(pars p)d n z lz i flag)):derives G(join A X w p n y ly z lz i j).
Proof.
 pose(table:=ArithmeticFusedSelectedIndexedBasis.signed _ _ _ _ _ _ _ _ _ _ H).
 eapply ArithmeticFusedSelectedTypedMarkView.application;[exact table|eapply and_left;eapply and_right;exact S|].
 intros K f o m eq orig L R;rewrite join_ren;pose(Y:=ren f X);pose(ww:=rr f w);pose(pp:=rr f p);pose(Pf:=rp f P).
 pose(hf:=ArithmeticFusedSelectedIndexedBasis.lift _ _ _ _ _ _ _ _ _ _ K f m H);destruct hf as [my signed mp paid cm paths book limit aux offset prev tree base ask].
 pose proof(m _ S)as old;rewrite ArithmeticFusedSelectedIndexedActivation.contents_ren,!ArithmeticBinaryConstructors.binary_rename in old;unfold stamp in old;rewrite !ArithmeticCallSyntax.pair_rename in old.
 pose(line:=ArithmeticFusedSelectedIndexedActivation.source _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(eq_reflexivity _ _)eq(eq_reflexivity _ _)(eq_reflexivity _ _)old).
 pose(loc:=and_left _ _ _ line).
 pose proof(m _ op)as oper;unfold ent in oper;cbn[pars]in oper;rewrite ArithmeticRankedRedexProgram.fact_rename,ArithmeticUniformStampObservers.rank_ren in oper.
 pose proof(m _ arg)as argv;unfold ent in argv;cbn[pars]in argv;rewrite ArithmeticRankedRedexProgram.fact_rename,ArithmeticUniformStampObservers.rank_ren in argv.
 eapply(ArithmeticFusedSelectedIndexedApplication.at_node K Y(rn f Z)Pf ww pp(rn f B)(rn f A)(rn f N)(rn f E)(rn f b)(rn f c)(rn f n)(rn f x)(rn f fn)(rn f a)(rn f T)o
  (rn f y)(rn f z)(rn f ly)(rn f lz)(rn f j)(rn f d)(rn f fg)(rn f fh)(rn f i)(rn f flag)Zero(rn f h0) my mp paid cm paths book limit aux offset prev orig loc L R oper argv).
 eapply ArithmeticFusedSelectedIndexedBasis.current;[exact ask|exact orig|eapply and_left;eapply and_right;exact loc].
Qed.
Theorem binder G X Z P w p A B h0 rootT N E b c n x f a l r j i y z ly lz v o bit T g h ga ha gt ht
 (H:state G X Z P w p A B h0 rootT)(S:derives G(input X Z P w N E b c n x(binary(tag bit)f a)(bind j i l r)(binary(tag bit)y z)(bind v o ly lz)T g h))
 (rL:derives G(rank X N f l ga ha))(rR:derives G(rank X(Succ N)a r gt ht)):derives G(kids A(cap X w)n y ly z lz).
Proof.
 pose(table:=ArithmeticFusedSelectedIndexedBasis.signed _ _ _ _ _ _ _ _ _ _ H).
 eapply(ArithmeticFusedSelectedTypedMarkView.binder G X Z bit N E f a T(bind j i l r));[exact table|eapply and_left;eapply and_right;exact S|].
 intros K k z0 i0 g0 T1 al bl m eq ann body L R;rewrite ArithmeticFusedSelectedIndexedBinder.outputs_ren,ArithmeticFusedSelectedQueryTable.cap_ren.
 pose(Y:=ren k X);pose(ww:=rr k w);pose(pp:=rr k p);pose(Pf:=rp k P).
 pose(hf:=ArithmeticFusedSelectedIndexedBasis.lift _ _ _ _ _ _ _ _ _ _ K k m H);destruct hf as [my signed mp paid cm paths book limit aux offset prev tree base ask].
 pose proof(m _ S)as new;rewrite ArithmeticFusedSelectedIndexedActivation.contents_ren,!ArithmeticBinaryConstructors.binary_rename in new;unfold bind in new;rewrite !ArithmeticCallSyntax.pair_rename in new.
 pose(loc:=and_left _ _ _ new);pose(typ:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ new)));pose(norm:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ new)))).
 unfold bind in eq;rewrite !ArithmeticCallSyntax.pair_rename in eq;pose(labels:=ArithmeticPairDeductions.second _ _ _ _ _ eq).
 pose(left:=symmetry _ _ _ (ArithmeticPairDeductions.first _ _ _ _ _ labels));pose(right:=symmetry _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ labels)).
 pose proof(m _ rL)as ra;unfold rank in ra;rewrite ArithmeticRankedRedexProgram.fact_rename in ra.
 pose proof(m _ rR)as rb;unfold rank in rb;rewrite ArithmeticRankedRedexProgram.fact_rename in rb.
 eapply(ArithmeticFusedSelectedIndexedBinder.at_fields K Y(rn k Z)Pf ww(rn k A)(rn k N)(rn k E)(rn k b)(rn k c)(rn k n)(rn k x)(rn k f)(rn k a)(rn k y)(rn k z)
 (rn k l)(rn k r)(rn k ly)(rn k lz)(rn k j)(rn k i)(rn k v)(rn k o)bit z0 i0 T1(rn k rootT)(rn k T)(rn k ga)(rn k ha)(rn k gt)(rn k ht)
 my paid cm paths aux base typ norm ann body loc);[| |exact ra|exact rb].
 - eapply ArithmeticFactTransport.transport;[|exact L];repeat first[split|apply eq_reflexivity|exact left|exact tt].
 - eapply ArithmeticFactTransport.transport;[|exact R];repeat first[split|apply eq_reflexivity|exact right|exact tt].
Qed.
End ArithmeticFusedSelectedIndexedRetained.
Print Assumptions ArithmeticFusedSelectedIndexedRetained.application.
Print Assumptions ArithmeticFusedSelectedIndexedRetained.binder.
