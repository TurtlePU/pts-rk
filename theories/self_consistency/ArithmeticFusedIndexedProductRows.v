(** Use both earlier source rows on the chosen frozen frame, including
    the new graded lookup and all inherited slots in the child frame. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticCallBounds ArithmeticExponentLaws ArithmeticNumericEnvelopes ArithmeticRawExponentBudget ArithmeticWorkerBodyRankOneResult ArithmeticMultiplicationLaws
 ArithmeticFusedFutureGuardedFrame ArithmeticFusedTerminalProductLift ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticModelCarrier
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors
 ArithmeticTypingOffsetSetup ArithmeticFusedFutureEntry ArithmeticFusedGradedLookup ArithmeticFusedIndexedReserve ArithmeticFusedIndexedLiftActivate
 ArithmeticFusedFramedRows ArithmeticFusedFramedRowsDispatch ArithmeticFusedFramedSetup ArithmeticFusedFramedNormal
 ArithmeticFusedZeroStructuralInputs ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameLift ArithmeticFusedZeroFrameLeaves
 ArithmeticFusedSpineBinder ArithmeticFusedIndexedProductEdge ArithmeticFusedIndexedFormationChildren ArithmeticFusedIndexedFormationRows ArithmeticFusedIndexedProductAssembly.
Module ArithmeticFusedIndexedProductRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module F:=ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax.
Module I:=ArithmeticFusedZeroStructuralInputs.ArithmeticFusedZeroStructuralInputs.
Module L:=ArithmeticFusedZeroFrameLift.ArithmeticFusedZeroFrameLift.
Module M:=ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves.
Module R:=ArithmeticFusedFramedRows.ArithmeticFusedFramedRows.
Module D0:=ArithmeticFusedFramedRowsDispatch.ArithmeticFusedFramedRowsDispatch.
Module U:=ArithmeticFusedFramedSetup.ArithmeticFusedFramedSetup.
Module S0:=ArithmeticFusedIndexedProductAssembly.ArithmeticFusedIndexedProductAssembly.
Module C0:=ArithmeticFusedIndexedFormationChildren.ArithmeticFusedIndexedFormationChildren.
Local Abbreviation P:=R.R.Parameters. Module B:=R.B. Module RR:=R.R.
Local Abbreviation pi:=(binary TPi). Local Abbreviation sort:=(unary TSort). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation one:=(Succ Zero). Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let o:=constr:(and_right _ _ _ h) in field o].
Definition width_code G w:derives G (Le w (ArithmeticWorkerBodyRankOneResult.code w)).
Proof.
 pose (m:=ArithmeticWorkerBodyRankOneResult.mass w). pose (K:=ArithmeticWorkerBodyRankOneResult.ceiling w).
 pose (z:=ArithmeticRawExponentBudget.weight K m).
 assert (h:derives G (Le w z)) by (eapply transitive;[eapply transitive;[apply successor_right,reflexive|apply ArithmeticWorkerBodyRankOneResult.image_mass]|];
 eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact (ArithmeticNumericEnvelopes.value_envelope G (Add K m))]]).
 eapply transitive;[exact h|eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower]].
 eapply right_equality;[|apply reflexive]. apply symmetry. eapply ArithmeticEquality.transitivity;[apply ArithmeticMultiplicationLaws.commutative|apply ArithmeticMultiplicationLaws.one_right].
Defined.
Definition grade_state G q seed a b n D (h:derives G (ArithmeticFusedGradedLookup.state q seed a n D)) (eq:derives G (Eq a b)):
 derives G (ArithmeticFusedGradedLookup.state q seed b n D).
Proof.
 pose proof (eq_subst G a b (ArithmeticFusedGradedLookup.state (RR.Q.rename_parameters S q) (shift_term seed) (Var 0) (shift_term n) (shift_term D)) eq) as f.
 unfold inst in f;rewrite !ArithmeticFusedGradedLookup.state_sub,!RR.Q.parameters_inst,!instantiate_shift_term in f;exact (f h).
Defined.
Definition grade_result G W seed a b n D u V (h:derives G (B.X.result W seed a n D u V)) (eq:derives G (Eq a b)):
 derives G (B.X.result W seed b n D u V).
Proof.
 pose proof (eq_subst G a b (B.X.result (RR.W.ren S W) (shift_term seed) (Var 0) (shift_term n) (shift_term D) (shift_term u) (shift_term V)) eq) as f.
 unfold inst in f;rewrite !B.X.result_sub,!ArithmeticFusedFutureGuardedFrame.parameters_inst,!instantiate_shift_term in f;exact (f h).
Defined.
Definition row G PF F0 p v z f X Z e d h y
 (ready:D0.ready G PF (F0,p)) (setup:U.ready G F0 p)
 (C:I.context G F0 v I.Product f) (bs:forall i,i<13->derives G (Le (z i) (F.box F0)))
 (O0:=F.origin F0) (H:=F.terminal F0) (q:=RR.core p) (seed:=RR.seed p) (g:=Add (RR.initial p) d)
 (n:=v 12) (D:=v 13) (E:=v 14) (N:=B.T.carrier O0) (top:=B.top O0 p) (ww:=U.width setup)
 (k:=f 0) (G0:=f 1) (A:=f 2) (B0:=f 3) (a:=f 7) (i:=f 8) (b:=f 9) (j:=f 10) (c:=f 11) (l:=f 12)
 (ch:derives G (L.at_child F0 z k G0 A n D E X)) (run:derives G (replaced H Zero n E (pi A B0) (pi X Z)))
 (dom:derives G (R.spec F0 p k G0 e d A (sort a))) (cod:derives G (R.spec F0 p (Succ k) (ext G0 A) e (Succ d) B0 (sort b)))
 (depth:derives G (Le (Succ d) N)) (paid:derives G (Le (Add N e) (Add d h))) (span:derives G (Le h (RR.Q.amount q)))
 (left:derives G (Eq h (Add one y))) (look:derives G (B.L.state q seed g n D))
 (slots:derives G (B.X.slots O0 H (RR.world p h) seed top k G0 n D E)):
 derives G (B.X.result (RR.world p e) seed g n D (pi X Z) (sort c)).
Proof.
 pose proof (D0.offsets _ _ _ ready) as mq. pose proof (I.fixed C M.terminal_model) as mh.
 pose proof (ArithmeticFusedSpineBinder.annotation G H false Zero n E A B0 X Z mh run) as ann.
 pose proof (C0.domain G F0 v I.Product f X C ann) as hd.
 pose proof (C0.range G F0 v I.Product f z X Z C bs ch run) as hc.
 pose proof (and_left _ _ _ ch) as stc. pose (vc:=L.child z n D X).
 pose proof (ArithmeticFusedIndexedFormationRows.bounds G F0 z k G0 A n D E X bs ch (U.data_bound setup)) as bc.
 assert (norm0:forall v' k' G' t u,derives G (F.state F0 v' k' G')->derives G (replaced H Zero (v' 12) (v' 14) t u)->derives G (norm H (v' 12) u)) by
 (intros; eapply ArithmeticFusedIndexedFormationRows.image_normal;[exact (I.fixed C)|eassumption|eassumption]).
 pose proof (norm0 v k G0 A X (I.frame C) ann) as nx. pose proof (norm0 vc (Succ k) (ext G0 A) B0 Z stc (and_left _ _ _ hc)) as nz.
 pose proof (norm0 v k G0 (sort a) (sort a) (I.frame C) (and_left _ _ _ (and_right _ _ _ hd))) as na.
 pose proof (norm0 vc (Succ k) (ext G0 A) (sort b) (sort b) stc (and_left _ _ _ (and_right _ _ _ hc))) as nb.
 assert (high0:forall n0 u,derives G (norm H n0 u)->derives G (Le u (normal_bound H))) by
 (intros n0 u hn;apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n0;u] 1 hn)).
 assert (sH:derives G (Le (normal_bound H) ww)) by (eapply transitive;[apply successor_right,reflexive|
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact (U.span setup)]]).
 assert (bn:derives G (Le n (normal_bound H))) by (apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;X] 0 nx)).
 assert (bx:derives G (Le X ww)) by (eapply transitive;[exact (high0 n X nx)|exact sH]).
 assert (xs:derives G (Le X seed)) by (eapply transitive;[exact bx|eapply transitive;[apply width_code|exact (U.code_seed setup)]]).
 assert (dex:derives G (Le d N)) by (eapply transitive;[apply successor_right,reflexive|exact depth]).
 assert (up_top:derives G (Le (Succ g) top)) by (eapply left_equality;[apply arithmetic,addition_successor|apply ArithmeticAdditionOrder.right_monotone;exact depth]).
 assert (fund:derives G (B.L.room q seed g)) by (eapply B.L.room_at;[apply ArithmeticAdditionOrder.right_monotone;exact dex|exact (U.grade_room setup)]).
 assert (form:derives G (typing (ArithmeticFusedFutureEntry.readout q) n D X (sort a))).
 { change (derives G (fact (RR.Q.out_aux q) (Succ (RR.Q.out_aux_bound q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [n;D;X;sort a])).
   pose proof (D0.size _ _ _ ready) as sz;pose proof (D0.table _ _ _ ready) as tb;cbn [fst snd] in sz,tb;fold q in sz,tb;rewrite <-sz,<-tb;field (and_right _ _ _ (and_right _ _ _ hd)). }
 pose proof (ArithmeticFusedIndexedLiftActivate.child G F0 v z q (RR.root p) h (RR.price p) y seed g top k G0 A X a i
   (U.dst_size setup) (U.dst_table setup) (U.fixed_origin setup) mq (I.fixed C) (I.frame C) ch
   (U.normal_room setup) slots look fund (U.world_room setup) span (U.root_ok setup) (ArithmeticOrderDeductions.right_equality _ _ _ _ (symmetry _ _ _ left) ltac:(apply reflexive)) up_top xs ann form (I.source C I.DomainGrade)) as both.
 pose proof (ArithmeticFusedIndexedFormationRows.observe G F0 p v k G0 A (sort a) X (sort a) e d h (I.small C) (I.frame C)
  dom (I.annotation _ _ _ _ _ C) dex paid span look slots ann ltac:(field hd) ltac:(field (and_right _ _ _ (and_right _ _ _ hd)))) as vdom.
 assert (yr:derives G (Le y (RR.Q.amount q))) by (eapply transitive;[|exact span];eapply right_equality;[apply symmetry;exact left|apply ArithmeticDigitBounds.extend_left]).
 assert (ge:derives G (Eq (Succ g) (Add (RR.initial p) (Succ d)))) by (apply symmetry,arithmetic,addition_successor).
 pose proof (ArithmeticFusedIndexedFormationRows.observe G F0 p vc (Succ k) (ext G0 A) B0 (sort b) Z (sort b) e (Succ d) y bc stc cod
  (I.range _ _ _ _ _ C) depth (ArithmeticFusedIndexedReserve.remainder G N d e h y paid left) yr
  (grade_state _ q seed _ _ _ _ (and_left _ _ _ both) ge) (and_right _ _ _ both) ltac:(field hc) ltac:(field hc)
  ltac:(field (and_right _ _ _ (and_right _ _ _ hc)))) as vcod.
 assert (low:forall op args,derives G (fact (syntax_table O0) (Succ (syntax_bound O0)) op args)->
  derives G (fact (RR.Q.src_original q) (Succ (RR.Q.src_bound q)) op args)) by (intros op args ok;eapply ArithmeticModelCarrier.original_fact;
  [exact (D0.small _ _ _ ready)|exact (original_model _ _ (I.fixed C M.origin_model))|exact (ArithmeticTypingOffsetSetup.source_original _ _ mq)|exact ok]).
 assert (room:derives G (Le (Add n e) ww)).
 { eapply transitive;[|exact (U.span setup)]. apply ArithmeticAdditionOrder.monotone;
   [apply successor_right;exact bn|eapply transitive;[|exact span];eapply transitive;[apply successor_right,reflexive|exact (ArithmeticFusedIndexedReserve.available G N d e h depth paid)]]. }
 pose proof (and_right _ _ _ (U.normal_room setup)) as hq.
 eapply (S0.product G (RR.world p e) ww (U.size setup) seed g n D X Z a i b j c l).
 - unfold S0.static,S0.rates,ArithmeticFusedIndexedProductEdge.funding;repeat first [exact mq|exact fund|exact (U.world_room setup)|exact (U.quote_room setup)|
   exact (U.width_price setup)|exact (U.code_price setup)|exact (U.code_seed setup)|exact (U.head setup)|exact (U.scope_room setup)|exact (U.raw_room setup)|
   exact (low _ _ (I.source C I.DomainGrade))|exact (low _ _ (I.source C I.RangeGrade))|exact (low _ _ (I.source C I.FormGrade))|exact (low _ _ (I.source C I.FormMaximum))|
   exact (transitive _ _ _ _ (high0 _ _ na) hq)|exact (transitive _ _ _ _ (high0 _ _ nb) hq)|apply and_intro].
 - unfold S0.terms;repeat first [exact (ArithmeticFusedFramedNormal.relative_normal G H q n X (U.normal_room setup) mh mq nx)|exact bx|exact room|exact look|
    exact (transitive _ _ _ _ (high0 _ _ nx) hq)|exact (transitive _ _ _ _ (high0 _ _ nz) hq)|exact (and_left _ _ _ both)|exact vdom|
    exact (grade_result G (RR.world p e) seed _ _ _ _ _ _ vcod (symmetry _ _ _ ge))|apply and_intro].
Defined.
End ArithmeticFusedIndexedProductRows.
Print Assumptions ArithmeticFusedIndexedProductRows.row.
