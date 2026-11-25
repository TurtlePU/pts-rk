(** A sorted product codomain of a literal application selects the two
    actual projected histories and the domain and codomain sorts. The
    recursive child judgments are required in one initialized offset frame. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax
 ArithmeticProjectedSortedHeads ArithmeticSourceBinderOffsets ArithmeticProjectedBinderBudget ArithmeticProjectedBinderOffsets ArithmeticProjectedBinderWeakening
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticSelectedCodomainLeaves ArithmeticTypingOffsetParameters ArithmeticSourceApplicationObservations ArithmeticSourceApplicationSelection ArithmeticTypedSourceApplicationCases ArithmeticSourceLocations
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticProductResidualHistories ArithmeticBetaProductTyping ArithmeticTypedSourceProductTyping
 ArithmeticGreedyBoundedEndpoint ArithmeticGreedyLocalPrice ArithmeticSelectedSourceHistories ArithmeticTypedSourceParallelContractum ArithmeticParallelPassObservation
 ArithmeticAuxiliaryTypingConstructors ArithmeticTypedSourceTransfer ArithmeticTypedSourceImages ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport
 ArithmeticContextInsertionSyntax ArithmeticSuccessorDeductions ArithmeticExponentLaws ArithmeticTypingOffsetOrigin ArithmeticFusedZeroBinderPrice ArithmeticOuterCodomainVariable ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticDomainSyntax ArithmeticParallelPassBounds ArithmeticGreedyProductProjection.
Module ArithmeticSourceSortedProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term.
Local Abbreviation ren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation raw P op xs:=(fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation exd:=(binary GExtend).
Local Abbreviation dst F:=(HereditaryNormalParameters (ArithmeticTypingOffsetParameters.out_bound F)(ArithmeticTypingOffsetParameters.out_aux_bound F) Zero Zero
 (ArithmeticTypingOffsetParameters.out_original F)(ArithmeticTypingOffsetParameters.out_aux F) Zero Zero).
Local Abbreviation ty:=ArithmeticNormalizedProgram.Typing.
Local Abbreviation nf:=ArithmeticNormalizedProgram.Normal.
Local Abbreviation typed:=ArithmeticProjectedBinderWeakening.typed.
Local Abbreviation sorted:=ArithmeticSelectedCodomainLeaves.sorted.
Local Abbreviation started:=ArithmeticSourceBinderOffsets.started.
Local Abbreviation fr:=ArithmeticParallelPassObservation.frame.
Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation share:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation branch:=ArithmeticProductResidualHistories.branches.
Local Abbreviation comp:=ArithmeticTypedSourceProductTyping.components.
Local Abbreviation obs:=ArithmeticSourceApplicationObservations.observations.
Local Abbreviation room:=ArithmeticProjectedBinderBudget.depth.
Local Opaque iterate ArithmeticParallelPassBounds.raw.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac fields:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition leaves F n D a b l r:=And (typed (dst F) n D l (srt a)) (typed (dst F)(Succ n)(exd D l) r (srt b)).
Definition children:=forall G b e mid stop r d h C p w s mode v q j k u z F A B ca av cb bv q0 y da db l rr0 lh rh,
 obs G b e mid stop r d h C p w s mode v q j k u z->
 derives G (started F (at_model mid)(at_model stop) v (p 0)(p 1)(w 2)(w 10)(w 14)(w 15))->
 derives G (Eq (w 11)(pi A B))->derives G (comp (at_model mid)(Succ(p 0))(exd (p 1)(w 10)) A B (w 17) ca av cb bv)->
 derives G (fr q0)->derives G (branch (ArithmeticParallelPassBounds.raw v)(q 1) q0 (p 0) Zero (w 2) A B z (w 15) y da db l rr0 lh rh)->
 derives G (leaves F (p 0)(p 1) ca cb l rr0).
Definition sizes v n D u c:=And (Le n (room v))(And (Le D (room v))(And (Le u (room v))(Le c (room v)))).
Lemma sizes_ren v n D u c f:rename_formula f (sizes v n D u c)=sizes (rn f v)(rn f n)(rn f D)(rn f u)(rn f c).
Proof. unfold sizes,room;cbn [rename_formula];rewrite iterate_rename;reflexivity. Qed.
Definition middle G P Q F v n D x U g gv (start:derives G (started F P Q v n D x U g gv)):
 derives G (ArithmeticTypedSourceTransfer.includes P (dst F)).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ start)) as src;pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ start))) as dstQ.
   pose proof (and_left _ _ _ (and_left _ _ _ start)) as mf.
   apply and_intro;[eapply and_left;exact src|apply and_intro;[eapply and_left;exact dstQ|]].
   apply and_intro.
   - eapply transitive;[eapply and_left;do 2 eapply and_right;exact src|exact (ArithmeticTypingOffsetModels.source_target_bound _ _ mf)].
   - eapply transitive;[do 3 eapply and_right;exact src|eapply transitive;[exact (ArithmeticTypingOffsetModels.source_target_bound _ _ mf)|exact (ArithmeticTypingOffsetSetup.original_auxiliary_capacity _ _ mf)]].
Qed.
Definition finish G P Q F v n D x U g gv A B u c cv a av b bv l r
 (start:derives G (started F P Q v n D x U g gv)) (S:derives G (sizes v n D u c))
 (C:derives G (comp P (Succ n)(exd D U) A B cv a av b bv)) (N:derives G (raw P Natural [c;cv]))
 (E:derives G (Eq u (pi l r))) (L:derives G (leaves F n D a b l r)):derives G (sorted Q n D u c).
Proof.
 pose proof (middle _ _ _ _ _ _ _ _ _ _ _ start) as mid.
 assert (K:derives G (Le (pi l r)(room v))) by (eapply left_equality;[exact E|get S]).
 assert (ta:derives G (typed (dst F) n D (pi l r)(srt c))).
 { eapply (ArithmeticProjectedSortedHeads.product _ F v n D l r a av b bv c cv);
 [get start|get S|get S|exact K|get S|get L|get L| | | |].
 all:first [eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ mid);first [get C|exact N]|eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Maximum _ mid);get C]. }
 assert (out:derives G (ArithmeticTypedSourceTransfer.includes (dst F) Q)) by (get start).
 pose proof (symmetry _ _ _ E) as back;apply and_intro;eapply ArithmeticFactTransport.transport;
 [|exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ty _ out (and_left _ _ _ ta))| |exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ nf _ out (and_right _ _ _ ta))];fields.
Qed.
Definition size_data G b e mid stop r d h C p w s mode v q j k u z (O:obs G b e mid stop r d h C p w s mode v q j k u z):
 derives G (sizes v (p 0)(p 1) z (w 16)).
Proof.
 pose proof (ArithmeticSourceApplicationObservations.paid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as rr0;destruct O as [bas D V F H K].
 assert (bound:derives G (Le (normal_bound (at_model mid)) v)) by (get rr0).
 pose proof (and_left _ _ _ D) as child;pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ child)))) as dx.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ child)))) as types.
 pose proof (ArithmeticTypedSourceImages.typed _ _ _ _ _ _ _ _ _ dx) as tx.
 assert (tc:derives G (typing (at_model mid) (Succ(p 0))(exd (p 1)(w 10))(w 11)(srt(w 16)))) by (get types).
 pose proof (ArithmeticGreedyBoundedEndpoint.from_next _ _ _ _ _ _ _ _ (and_right _ _ _ K)) as zz.
 assert (we:derives G (Le v (room v))) by apply increasing.
 apply and_intro;[|apply and_intro;[|apply and_intro]].
 - eapply transitive;[exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ty [p 0;p 1;w 2;w 10] 0 tx)|eapply transitive;[exact bound|exact we]].
 - eapply transitive;[exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ty [p 0;p 1;w 2;w 10] 1 tx)|eapply transitive;[exact bound|exact we]].
 - eapply transitive;[apply ArithmeticGreedyLocalPrice.endpoint;eapply and_left;exact zz|apply height_monotone;lia].
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|].
   eapply transitive;[exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ty [Succ(p 0);exd (p 1)(w 10);w 11;srt(w 16)] 3 tc)|eapply transitive;[exact bound|exact we]].
Qed.
Local Ltac obs_m G m O:=constr:(ArithmeticSourceApplicationObservations.lift G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O).
Local Ltac component m X:=let k:=fresh in pose proof (m _ X) as k;rewrite ArithmeticTypedSourceProductTyping.components_rename,ArithmeticBinaryConstructors.binary_rename,at_model_rename in k;exact k.
Local Ltac tag m X:=let k:=fresh in pose proof (m _ X) as k;cbn [rename_formula] in k;rewrite ArithmeticBinaryConstructors.binary_rename in k;exact k.
Local Ltac sorted_ren:=rewrite ArithmeticOuterCodomainVariable.sorted_ren,at_model_rename.
Definition at_node (step:children) G b e mid stop r d h C p w s mode v q j k u z A B ca av cb bv q0 y da db l rr0 lh rh
 (O:obs G b e mid stop r d h C p w s mode v q j k u z) (E:derives G (Eq (w 11)(pi A B)))
 (CG:derives G (comp (at_model mid)(Succ(p 0))(exd (p 1)(w 10)) A B (w 17) ca av cb bv))
 (Q0:derives G (fr q0))
 (BG:derives G (branch (ArithmeticParallelPassBounds.raw v)(q 1) q0 (p 0) Zero (w 2) A B z (w 15) y da db l rr0 lh rh)):
 derives G (sorted (at_model stop)(p 0)(p 1) z (w 16)).
Proof.
 eapply (ArithmeticSourceBinderOffsets.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O);intros J f F m st;sorted_ren.
 let ch:=obs_m G m O in pose proof ch as child.
 rewrite !at_model_rename in st.
 assert (cg:derives J (comp (at_model (moved f mid))(Succ(rn f (p 0)))(exd (rn f (p 1))(rn f (w 10)))(rn f A)(rn f B)(rn f (w 17))(rn f ca)(rn f av)(rn f cb)(rn f bv))) by (component m CG).
 pose proof (m _ BG) as bb;rewrite ArithmeticProductResidualHistories.branches_ren,ArithmeticParallelPassBounds.raw_rename in bb.
 pose proof (m _ Q0) as qq;rewrite ArithmeticParallelPassObservation.frame_rename in qq.
 pose proof (step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F (rn f A)(rn f B)(rn f ca)(rn f av)(rn f cb)(rn f bv) (rr f q0)(rn f y)(rn f da)(rn f db)(rn f l)(rn f rr0)(rn f lh)(rn f rh)
 child st ltac:(tag m E) cg qq bb) as res.
 pose proof (size_data _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ child) as charge0.
 destruct child as [bas D V fr0 H K];pose proof (and_left _ _ _ D) as inputs;pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ inputs)))) as types.
 eapply (finish _ _ _ F _ _ _ _ _ _ _ (rn f A)(rn f B) _ _ _ (rn f ca)(rn f av)(rn f cb)(rn f bv)(rn f l)(rn f rr0) st charge0 cg);[get types|eapply and_left;do 3 eapply and_right;exact bb|exact res].
Qed.
Definition with_grades (step:children) G b e mid stop r d h C p w s mode v q j k u z A B ca av cb bv
 (O:obs G b e mid stop r d h C p w s mode v q j k u z) (E:derives G (Eq (w 11)(pi A B)))
 (CG:derives G (comp (at_model mid)(Succ(p 0))(exd (p 1)(w 10)) A B (w 17) ca av cb bv)):
 derives G (sorted (at_model stop)(p 0)(p 1) z (w 16)).
Proof.
 pose proof O as ch;destruct ch as [bas D V F H K].
 eapply (ArithmeticProductResidualHistories.next G (share v q) (p 0)(w 11) A B (w 2) z (w 15) k);
 [exact (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ F)|exact E|eapply and_right;exact K|].
 intros J f q0 y da db l rr0 lh rh m fr0 bg;sorted_ren.
 cbn [ArithmeticTypedSourceParallelContractum.shared nth] in bg;rewrite ArithmeticParallelPassBounds.raw_rename in bg.
 let ch:=obs_m G m O in pose proof ch as child.
 eapply (at_node step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn f A)(rn f B)(rn f ca)(rn f av)(rn f cb)(rn f bv) q0 y da db l rr0 lh rh child);
 [tag m E|component m CG|exact fr0|exact bg].
Qed.
(** The codomain child receives the shifted argument appearing in its raw
    history together with both of its normalized judgments in the extended
    target context. The two recursive calls use the same offset tables. *)
Definition enter G b e mid stop r d h C p w s mode v q j k u z F A B ca av cb bv q0 y da db l rr0 lh rh
 (O:obs G b e mid stop r d h C p w s mode v q j k u z)
 (st:derives G (started F (at_model mid)(at_model stop) v (p 0)(p 1)(w 2)(w 10)(w 14)(w 15)))
 (cg:derives G (comp (at_model mid)(Succ(p 0))(exd (p 1)(w 10)) A B (w 17) ca av cb bv))
 (bg:derives G (branch (ArithmeticParallelPassBounds.raw v)(q 1) q0 (p 0) Zero (w 2) A B z (w 15) y da db l rr0 lh rh))
 (left:derives G (typed (dst F)(p 0)(p 1) l (srt ca)))
 (right:forall J f Z,ext G J f->
 derives J (ArithmeticTypingOffsetOrigin.shifted (ren f F) Zero (rn f (w 10)) Z)->
 derives J (ArithmeticProjectedBinderOffsets.value (ren f F)(rn f (p 0))(rn f (p 1))(rn f (w 2))(rn f (w 10))(Succ Zero)(exd (rn f (p 1))(rn f l))(rn f y) Z)->
 derives J (ArithmeticProjectedBinderOffsets.judgments (ren f F)(Add (rn f (p 0))(Succ Zero))(exd (rn f (p 1))(rn f l))(rn f y) Z (rn f (w 14)))->
 derives J (typed (dst (ren f F))(Succ (rn f (p 0)))(exd (rn f (p 1))(rn f l))(rn f rr0)(srt (rn f cb)))):
 derives G (leaves F (p 0)(p 1) ca cb l rr0).
Proof.
 pose proof (middle _ _ _ _ _ _ _ _ _ _ _ st) as inc.
 pose proof (ArithmeticSourceApplicationObservations.paid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as paid.
 destruct O as [bas D V frame0 H K];pose proof (and_left _ _ _ D) as inputs;pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ inputs)))) as dx.
 pose proof (ArithmeticTypedSourceImages.typed _ _ _ _ _ _ _ _ _ dx) as tx.
 assert (nb:derives G (Le (normal_bound (at_model mid)) v)) by (get paid).
 pose proof (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G (normal_bound (at_model mid)) (normal_table (at_model mid)) ty [p 0;p 1;w 2;w 10]) as field.
 assert (nn:derives G (Le (p 0) v)) by (eapply transitive;[exact (field 0 tx)|exact nb]).
 assert (dd:derives G (Le (p 1) v)) by (eapply transitive;[exact (field 1 tx)|exact nb]).
 pose proof (ArithmeticGreedyBoundedEndpoint.from_next _ _ _ _ _ _ _ _ (and_right _ _ _ K)) as obs0.
 assert (zz:derives G (Le z (iterate 301 v))) by (eapply ArithmeticGreedyLocalPrice.endpoint;eapply and_left;exact obs0).
 assert (eqz:derives G (Eq z (pi l rr0))) by (eapply and_left;do 3 eapply and_right;exact bg).
 assert (ll:derives G (Le l (iterate 301 v))) by (eapply transitive;[eapply ArithmeticCallBounds.forget_successor;apply ArithmeticBinaryConstructors.first_bound|eapply left_equality;[exact eqz|exact zz]]).
 assert (lt0:derives G (typed (dst F)(Add (p 0) Zero)(p 1) l (srt ca))).
 { assert (eqn:derives G (Eq (p 0)(Add (p 0) Zero))) by (apply symmetry,arithmetic,addition_zero).
   apply and_intro;eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ left)| |exact (and_right _ _ _ left)];fields. }
 eapply (ArithmeticProjectedBinderOffsets.advance G F (p 0)(p 1)(w 2)(w 10) Zero (p 1)(w 2)(w 10)(w 14)(w 15)(ArithmeticParallelPassBounds.raw v)(q 1)(ArithmeticProjectedBinderBudget.data v) l ca av y).
 - do 2 eapply and_left;exact st.
 - get st.
 - get st.
 - eapply ArithmeticProjectedBinderBudget.local;[get st| | | | |exact lt0|eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ inc);get cg].
   + eapply transitive;[eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|apply (ArithmeticExponentLaws.lower _ v)]|apply (height_monotone 1 347);lia].
   + eapply transitive;[eapply (ArithmeticFusedZeroBinderPrice.two exd _ (ArithmeticContextInsertionSyntax.binary_subst GExtend) eq_refl _ _ _ (iterate 301 v));[eapply transitive;[exact dd|apply increasing]|exact ll]|].
     change (derives G (Le (iterate (height (exd (Var 0)(Var 1))+301) v)(iterate 347 v)));apply height_monotone;vm_compute;lia.
   + eapply left_equality;[apply symmetry,arithmetic,addition_zero|eapply transitive;[exact nn|apply increasing]].
   + eapply transitive;[exact ll|apply height_monotone;lia].
 - eapply and_left;eapply and_right;exact frame0.
 - eapply and_left;exact bg.
 - intros J f Z m sh va jj;unfold leaves;cbn [rename_formula];rewrite !ArithmeticProjectedBinderWeakening.typed_ren,!ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename.
   apply and_intro;[pose proof (m _ left) as t;rewrite ArithmeticProjectedBinderWeakening.typed_ren,ArithmeticArgumentPruning.unary_rename in t;exact t|exact (right _ _ _ m sh va jj)].
Qed.
Theorem application (step:children) G b e mid stop r d h C p w s mode v q j k u z A B
 (O:obs G b e mid stop r d h C p w s mode v q j k u z) (E:derives G (Eq (w 11)(pi A B))):
 derives G (sorted (at_model stop)(p 0)(p 1) z (w 16)).
Proof.
 pose proof (ArithmeticSourceApplicationObservations.paid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as paid.
 pose proof O as ch;destruct ch as [bas D V F H K];pose proof (and_left _ _ _ D) as child;pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ child)))) as types.
 assert (tc:derives G (typing (at_model mid)(Succ(p 0))(exd (p 1)(w 10))(w 11)(srt (w 16)))) by (get types).
 assert (nc:derives G (ArithmeticHereditaryNormalSyntax.normal (at_model mid)(Succ(p 0))(w 11))) by (get types).
 assert (t0:derives G (typing (at_model mid)(Succ(p 0))(exd (p 1)(w 10))(pi A B)(srt (w 16)))) by (eapply ArithmeticFactTransport.transport;[|exact tc];fields).
 assert (n0:derives G (ArithmeticHereditaryNormalSyntax.normal (at_model mid)(Succ(p 0))(pi A B))) by (eapply ArithmeticFactTransport.transport;[|exact nc];fields).
 eapply (ArithmeticBetaProductTyping.at_sort G (at_model mid)(Succ(p 0))(exd (p 1)(w 10)) A B (srt (w 16))(w 16)(w 17));[get paid|exact n0|exact t0|apply eq_reflexivity|get types|].
 intros J f ca av cb bv m cg;sorted_ren;rewrite ArithmeticBinaryConstructors.binary_rename,at_model_rename in cg.
 let oo:=obs_m G m O in pose proof oo as obs0.
 eapply (with_grades step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn f A)(rn f B) ca av cb bv obs0);[tag m E|exact cg].
Qed.
End ArithmeticSourceSortedProduct.
Print Assumptions ArithmeticSourceSortedProduct.application.
