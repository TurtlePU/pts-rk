(** A lambda's two grade readings survive a checked offset at every cutoff.
    The shifted annotation and body come from the same original offset row.
    The body's observed grade is transported at successor cutoff. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticBinaryConstructors
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticScopeViews ArithmeticCallSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticTreeDeductions ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticRankedCompactRows ArithmeticRankedOccurrenceInduction ArithmeticRankedOffsetSupply
 ArithmeticRankStampShiftSupply ArithmeticRankStampShiftSyntax ArithmeticOffsetShiftProgram ArithmeticOffsetShiftNodeView ArithmeticOffsetGradeRecovery
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier ArithmeticOffsetShiftCoherenceSetup ArithmeticDomainSyntax ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopySweepCode
 ArithmeticFusedOccurrenceCopySweepChain ArithmeticOccurrenceRouteAlternatives ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedOffsetReading.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation read:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation raw:=ArithmeticCheckerFacts.fact. Local Abbreviation rm:=ArithmeticCheckerFacts.model.
Local Abbreviation om:=ArithmeticOffsetShiftProgram.model. Local Abbreviation shifted:=ArithmeticOffsetShiftProgram.fact. Local Abbreviation model:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation ent:=ArithmeticRankedRedexCases.entry. Local Abbreviation lam:=(binary TLam). Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation size:=ArithmeticRankStampShiftSupply.size. Local Abbreviation table0:=ArithmeticOffsetGradeRecovery.table. Local Abbreviation side:=ArithmeticFusedOccurrenceCopySweepCode.side.
Local Abbreviation lang:=ArithmeticFusedOccurrenceCopyInterface.language. Local Abbreviation next:=ArithmeticBinaryConstructors.next.
Definition table V W R Z:=table0(size V W) Z R (Succ W).
Lemma size_bounds G V W:derives G(And(Le V(size V W))(Le W(size V W))).
Proof. pose (q:=Succ(Add V W));assert (b:derives G(Le q(size V W))) by exact(ArithmeticCallBounds.call_field G Context [q;q;q;q;q;q]0).
 apply and_intro;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticCallBounds.forget_successor;exact b|
 apply ArithmeticDigitBounds.extend_left|apply ArithmeticCallBounds.forget_successor;exact b]. Qed.
Definition changed (s:fs) A b i:=match i with 0=>A|1=>b|_=>s i end.
Definition node G w W R Z O U Y n t l i j k amount m u A b (s:fs)
 (M:derives G(model w))(N:derives G(model(table(w 0)W R Z)))(raw0:derives G(rm W R(Succ W)))(off0:derives G(om O Y(Succ O)U(Succ O)))
 (bounds:forall h,h<7->derives G(Le(s h)(w 0)))(old:derives G(side(w 0)(w 1)n t l i j s 0))
 (sh:derives G(shifted U(Succ O)(Succ k) amount(s 1)b))(sc:derives G(raw R(Succ W)Scope[m;u]))(eq:derives G(Eq u(lam A b))):
 derives G(read(table(w 0)W R Z)m u l i j).
Proof.
 assert(sf:derives G(raw R(Succ W)Scope[m;lam A b])) by
 (eapply ArithmeticFactTransport.transport;[|exact sc];repeat first[split|exact tt|apply eq_reflexivity|exact eq]).
 pose (children:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.LamNode W R m A b raw0 sf).
 pose (bod:=ArithmeticRankedOffsetSupply.observed G (w 0)(w 1)(w 2)(w 3)W R Z O U Y(s 5)(Succ n)(s 1)(s 4)j(s 6)(Succ k)amount(Succ m)b M (and_right _ _ _ (and_right _ _ _ old)) raw0 N off0 sh(and_right _ _ _ children)).
 pose (room:=size_bounds G(w 0)W).
 eapply(ArithmeticFusedOccurrenceCopyInterface.pack G(table(w 0)W R Z)m u l i j (changed s A b)0).
 - intros h H;rewrite Nat.add_0_r;destruct h as [|[|h]].
   + eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact(ArithmeticCheckerFacts.field_bound _ _ _ Scope [m;A]1(and_left _ _ _ children))|eapply and_right;exact room].
   + eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact(ArithmeticCheckerFacts.field_bound _ _ _ Scope [Succ m;b]1(and_right _ _ _ children))|eapply and_right;exact room].
   + eapply transitive;[apply bounds;exact H|eapply and_left;exact room].
 - apply and_intro;[exact eq|apply and_intro;[eapply and_left;eapply and_right;exact old|exact bod]].
Qed.
Local Ltac lift H m rule:=let a:=fresh in pose proof (m _ H)as a;rewrite rule in a;exact a.
Definition at_side G w W R Z O U Y n t l i j k amount m u (s:fs)
 (M:derives G(model w))(N:derives G(model(table(w 0)W R Z)))(raw0:derives G(rm W R(Succ W)))(off0:derives G(om O Y(Succ O)U(Succ O)))
 (bounds:forall h,h<7->derives G(Le(s h)(w 0)))(old:derives G(side(w 0)(w 1)n t l i j s 0))
 (sh:derives G(shifted U(Succ O)k amount t u))(sc:derives G(raw R(Succ W)Scope[m;u])):
 derives G(read(table(w 0)W R Z)m u l i j).
Proof.
 assert (rawlam:derives G(shifted U(Succ O)k amount(lam(s 0)(s 1))u)) by
 (eapply ArithmeticFactTransport.transport;[|exact sh];repeat first[split|exact tt|apply eq_reflexivity|eapply and_left;exact old]).
 pose (view:=ArithmeticOffsetShiftNodeView.node_view G ArithmeticBinaryConstructors.LamNode O Y(Succ O)U k amount(s 0)(s 1)u off0 rawlam).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact view];unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 match goal with |-derives (?head::?K) _=>pose (f:=fun i=>2+i);pose (mv:=ArithmeticSourceModelWitnesses.under_block 2 G O head);pose (node0:=here K head)end.
 pose proof (mv _ N)as nn;unfold model,table,table0 in nn;rewrite ArithmeticRankedRedexProgram.model_rename,ArithmeticRankStampShiftSupply.size_rename in nn.
 assert (E:forall h,rn f(table(w 0)W R Z h)=table(rn f(w 0))(rn f W)(rn f R)(rn f Z)h) by (intros [|[|[|h]]];first[apply ArithmeticRankStampShiftSupply.size_rename|reflexivity]).
 rewrite(ArithmeticFusedOccurrenceCopyInterface.reading_ext (rr f(table(w 0)W R Z))(table(rn f(w 0))(rn f W)(rn f R)(rn f Z)) _ _ _ _ _ E).
 eapply(node _ (rr f w)(rn f W)(rn f R)(rn f Z)(rn f O)(rn f U)(rn f Y)(rn f n)(rn f t)(rn f l)(rn f i)(rn f j)(rn f k)(rn f amount)(rn f m)(rn f u)(Var 1)(Var 0)(rr f s)).
 - exact(ArithmeticRankedOccurrenceInduction.lift_model G w _ f mv M).
 - exact nn.
 - lift raw0 mv ArithmeticCheckerFacts.model_rename.
 - lift off0 mv ArithmeticOffsetShiftProgram.model_rename.
 - intros h H;exact(mv _ (bounds h H)).
 - lift old mv ArithmeticFusedOccurrenceCopySweepChain.side_ren.
 - do 2 eapply and_right;exact node0.
 - lift sc mv ArithmeticCheckerFacts.fact_rename.
 - eapply and_left;exact node0.
Qed.
Theorem observed G w W R Z O U Y n t l i j k amount m u
 (M:derives G(model w))(N:derives G(model(table(w 0)W R Z)))(raw0:derives G(rm W R(Succ W)))(off0:derives G(om O Y(Succ O)U(Succ O)))
 (old:derives G(read w n t l i j))(sh:derives G(shifted U(Succ O)k amount t u))(sc:derives G(raw R(Succ W)Scope[m;u])):
 derives G(read(table(w 0)W R Z)m u l i j).
Proof.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch lang G true w t l n i j);[exact old|].
 intros J f s mv bounds row;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 assert (E:forall h,rn f(table(w 0)W R Z h)=table(rn f(w 0))(rn f W)(rn f R)(rn f Z)h) by (intros [|[|[|h]]];first[apply ArithmeticRankStampShiftSupply.size_rename|reflexivity]).
 rewrite(ArithmeticFusedOccurrenceCopyInterface.reading_ext (rr f(table(w 0)W R Z))(table(rn f(w 0))(rn f W)(rn f R)(rn f Z)) _ _ _ _ _ E).
 eapply(at_side J(rr f w)(rn f W)(rn f R)(rn f Z)(rn f O)(rn f U)(rn f Y)(rn f n)(rn f t)(rn f l)(rn f i)(rn f j)(rn f k)(rn f amount)(rn f m)(rn f u)s).
 - exact(ArithmeticRankedOccurrenceInduction.lift_model G w _ f mv M).
 - pose proof(mv _ N)as nn;unfold model,table,table0 in nn;rewrite ArithmeticRankedRedexProgram.model_rename,ArithmeticRankStampShiftSupply.size_rename in nn;exact nn.
 - lift raw0 mv ArithmeticCheckerFacts.model_rename.
 - lift off0 mv ArithmeticOffsetShiftProgram.model_rename.
 - exact bounds.
 - exact row.
 - lift sh mv ArithmeticOffsetShiftProgram.fact_rename.
 - lift sc mv ArithmeticCheckerFacts.fact_rename.
Qed.
Theorem register G p q n m t l i j v z (M:derives G(model p))(N:derives G(model q))
 (prior:derives G(read p n t l i j))(here0:derives G(read q m t l v z)):derives G(read q m t l i j).
Proof.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch lang G true p t l n i j);[exact prior|].
 intros J f s mv _ a;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 pose proof(mv _ here0)as now;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren in now.
 pose (P:=rr f p);pose (Q:=rr f q);pose (pm:=ArithmeticRankedOccurrenceInduction.lift_model G p J f mv M);pose (qm:=ArithmeticRankedOccurrenceInduction.lift_model G q J f mv N).
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch lang J true Q(rn f t)(rn f l)(rn f m)(rn f v)(rn f z));[exact now|].
 intros K g r mg bounds b;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 assert (ca:derives J(side(P 0)(P 1)(rn f n)(rn f t)(rn f l)(rn f i)(rn f j)s 0)) by exact a.
 pose proof(mg _ ca)as ar;rewrite ArithmeticFusedOccurrenceCopySweepChain.side_ren in ar.
 pose (both:=ArithmeticFusedOccurrenceCopySweepChain.same_entry K(rr g P)(rr g Q)(rn g(rn f n))(rn g(rn f m))(rn g(rn f t))(rn g(rn f l))
 (rn g(rn f i))(rn g(rn f j))(rn g(rn f v))(rn g(rn f z))(rr g s)0 r 0
 (ArithmeticRankedOccurrenceInduction.lift_model J P K g mg pm)(ArithmeticRankedOccurrenceInduction.lift_model J Q K g mg qm)ar b).
 eapply(ArithmeticFusedOccurrenceCopyInterface.pack K(rr g Q)_ _ _ _ _ r 0);
 [intros h Hb;rewrite Nat.add_0_r;apply bounds;exact Hb|eapply ArithmeticFusedOccurrenceCopyInterface.change;[apply symmetry;eapply and_left;exact both|apply symmetry;eapply and_right;exact both|exact b]].
Qed.
Theorem register_row G old p n m t l i j cap g h A b (M:derives G(model old))(P:derives G(model p))
 (R:derives G(read old n t l i j))(row:derives G(ent p cap m t l g h))(L:derives G(Eq t(lam A b))):derives G(read p m t l i j).
Proof.
 eapply(ArithmeticRankedRedexCases.invert G p cap m t l g h _ P row);intros K f mv k s bounds ed en et el eg eh tests kids.
 pose proof(mv _ L)as e;change(derives K(Eq(rn f t)(rn f(lam A b))))in e;rewrite ArithmeticBinaryConstructors.binary_rename in e.
 pose(typed:=transitivity _ _ _ _ et e);destruct k as [[]|[]|[]];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact typed];discriminate].
 rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren;pose proof(mv _ R)as previous;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren in previous.
 eapply(register K(rr f old)(rr f p)(rn f n)(rn f m)(rn f t)(rn f l)(rn f i)(rn f j)(s 10)(s 7));
 [exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ mv M)|exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ mv P)|exact previous|].
 eapply(ArithmeticFusedOccurrenceCopyInterface.from_rows K(rr f p)(s 0)(rn f m)(rn f t)(rn f l)(s 11)(Succ Zero)(s 2)(s 3)(s 4)(s 5)(s 10)(s 7)(s 6)(s 8)(s 9)).
 - apply symmetry;exact et.
 - apply symmetry;exact el.
 - pose proof(mv _ row)as r0;unfold ent in r0|-*;rewrite ArithmeticRankedRedexProgram.fact_rename in r0.
   eapply ArithmeticFactTransport.transport;[|exact r0];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;assumption].
 - eapply ArithmeticFactTransport.transport;[|exact(fst kids)];repeat first[split|exact tt|apply eq_reflexivity|exact en].
 - eapply ArithmeticFactTransport.transport;[|exact(snd kids)];repeat first[split|exact tt|apply eq_reflexivity|apply successor;exact en].
Qed.
Theorem offset G P w Z n t l i j cutoff amount u (C:derives G(ArithmeticOffsetSubstitutionSetup.conditions P))
 (M:derives G(model w))(N:derives G(model(table(w 0)(ArithmeticOffsetSubstitutionSetup.raw_source_bound P)(ArithmeticOffsetSubstitutionSetup.raw_source_table P) Z)))
 (A:derives G(Le amount(ArithmeticOffsetSubstitutionSetup.source_bound P)))(K:derives G(Le cutoff n))
 (st:derives G(raw(ArithmeticOffsetSubstitutionSetup.source_table P)(Succ(ArithmeticOffsetSubstitutionSetup.source_bound P))Scope[n;t]))
 (sh:derives G(ArithmeticOffsetShiftCoherenceSetup.renamed(ArithmeticOffsetSubstitutionSetup.coherence P)cutoff amount t u))
 (prior:derives G(read w n t l i j)):
 derives G(read(table(w 0)(ArithmeticOffsetSubstitutionSetup.raw_source_bound P)(ArithmeticOffsetSubstitutionSetup.raw_source_table P)Z)(Add n amount)u l i j).
Proof.
 eapply observed;[exact M|exact N|exact(ArithmeticOffsetSubstitutionSetup.raw_source_model _ _ C)|
 exact(ArithmeticOffsetShiftCoherenceSetup.offset_model _ _ (ArithmeticOffsetSubstitutionSetup.coherence_conditions _ _ C))|exact prior|exact sh|
 exact(ArithmeticOffsetSubstitutionCarrier.offset_scope G P n cutoff amount t u C A K st sh)].
Qed.
End ArithmeticFusedSelectedOffsetReading.
Print Assumptions ArithmeticFusedSelectedOffsetReading.observed.
Print Assumptions ArithmeticFusedSelectedOffsetReading.register.
Print Assumptions ArithmeticFusedSelectedOffsetReading.offset.
Print Assumptions ArithmeticFusedSelectedOffsetReading.register_row.
