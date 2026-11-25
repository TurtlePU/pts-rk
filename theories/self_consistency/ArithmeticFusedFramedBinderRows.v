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
 ArithmeticFusedSpineBinder ArithmeticFusedIndexedProductEdge ArithmeticFusedIndexedFormationChildren ArithmeticFusedIndexedFormationRows ArithmeticFusedIndexedProductAssembly ArithmeticFusedFramedLambdaAssembly ArithmeticFusedPathAnnotation ArithmeticLiftedEnvironmentSyntax.
Module ArithmeticFusedFramedBinderRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation P:=ArithmeticFusedFramedRows.R.Parameters.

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
 pose proof (eq_subst G a b (ArithmeticFusedGradedLookup.state (ArithmeticFusedFramedRows.R.Q.rename_parameters S q) (shift_term seed) (Var 0) (shift_term n) (shift_term D)) eq) as f.
 unfold inst in f;rewrite !ArithmeticFusedGradedLookup.state_sub,!ArithmeticFusedFramedRows.R.Q.parameters_inst,!instantiate_shift_term in f;exact (f h).
Defined.
Definition grade_result G W seed a b n D u V (h:derives G (ArithmeticFusedFramedRows.B.X.result W seed a n D u V)) (eq:derives G (Eq a b)):
 derives G (ArithmeticFusedFramedRows.B.X.result W seed b n D u V).
Proof.
 pose proof (eq_subst G a b (ArithmeticFusedFramedRows.B.X.result (ArithmeticFusedFramedRows.R.W.ren S W) (shift_term seed) (Var 0) (shift_term n) (shift_term D) (shift_term u) (shift_term V)) eq) as f.
 unfold inst in f;rewrite !ArithmeticFusedFramedRows.B.X.result_sub,!ArithmeticFusedFutureGuardedFrame.parameters_inst,!instantiate_shift_term in f;exact (f h).
Defined.
Definition observed F0 p (v z f:nat->term) X Z e d y w size:=
 let P0:=ArithmeticFusedFramedRows.R.world p e in let q:=ArithmeticFusedFramedRows.R.core p in let seed:=ArithmeticFusedFramedRows.R.seed p in let g:=Add (ArithmeticFusedFramedRows.R.initial p) d in
 let n:=v 12 in let D:=v 13 in let a:=f 7 in let b:=f 9 in
 And (ArithmeticFusedFramedLambdaAssembly.static P0 w size seed g n D X Z a (f 8) b (f 10))
 (And (ArithmeticFusedIndexedProductAssembly.terms P0 w seed g n D X Z a b)
 (And (ArithmeticFusedPathAnnotation.normal q (Succ n) Z) (And (Le Z w)
 (And (Le (Add (Succ n) e) w) (And (Le y (ArithmeticFusedFramedRows.R.Q.amount q))
 (ArithmeticFusedFramedRows.B.X.slots (ArithmeticFusedZeroFrameSyntax.origin F0) (ArithmeticFusedZeroFrameSyntax.terminal F0) (ArithmeticFusedFramedRows.R.world p y) seed (ArithmeticFusedFramedRows.B.top (ArithmeticFusedZeroFrameSyntax.origin F0) p)
 (Succ (f 0)) (ext (f 1) (f 2)) (Succ n) (ext D X) (ArithmeticLiftedEnvironmentSyntax.lifted (z 12)))))))).
Definition observe G PF F0 p v z rule f X Z e d h y
 (ready:ArithmeticFusedFramedRowsDispatch.ready G PF (F0,p)) (setup:ArithmeticFusedFramedSetup.ready G F0 p)
 (C:ArithmeticFusedZeroStructuralInputs.context G F0 v rule f) (bs:forall i,i<13->derives G (Le (z i) (ArithmeticFusedZeroFrameSyntax.box F0)))
 (O0:=ArithmeticFusedZeroFrameSyntax.origin F0) (H:=ArithmeticFusedZeroFrameSyntax.terminal F0) (q:=ArithmeticFusedFramedRows.R.core p) (seed:=ArithmeticFusedFramedRows.R.seed p) (g:=Add (ArithmeticFusedFramedRows.R.initial p) d)
 (n:=v 12) (D:=v 13) (E:=v 14) (N:=ArithmeticFusedFramedRows.B.T.carrier O0) (top:=ArithmeticFusedFramedRows.B.top O0 p) (ww:=ArithmeticFusedFramedSetup.width setup)
 (k:=f 0) (G0:=f 1) (A:=f 2) (B0:=f 3) (a:=f 7) (i:=f 8) (b:=f 9) (j:=f 10) (c:=f 11) (l:=f 12)
 (ch:derives G (ArithmeticFusedZeroFrameLift.at_child F0 z k G0 A n D E X)) (run:derives G (replaced H Zero n E (pi A B0) (pi X Z)))
 (dom:derives G (ArithmeticFusedFramedRows.spec F0 p k G0 e d A (sort a))) (cod:derives G (ArithmeticFusedFramedRows.spec F0 p (Succ k) (ext G0 A) e (Succ d) B0 (sort b)))
 (depth:derives G (Le (Succ d) N)) (paid:derives G (Le (Add N e) (Add d h))) (span:derives G (Le h (ArithmeticFusedFramedRows.R.Q.amount q)))
 (left:derives G (Eq h (Add one y))) (look:derives G (ArithmeticFusedFramedRows.B.L.state q seed g n D))
 (slots:derives G (ArithmeticFusedFramedRows.B.X.slots O0 H (ArithmeticFusedFramedRows.R.world p h) seed top k G0 n D E)):
 derives G (observed F0 p v z f X Z e d y ww (ArithmeticFusedFramedSetup.size setup)).
Proof.
 pose proof (ArithmeticFusedFramedRowsDispatch.offsets _ _ _ ready) as mq. pose proof (ArithmeticFusedZeroStructuralInputs.fixed C ArithmeticFusedZeroFrameLeaves.terminal_model) as mh.
 pose proof (ArithmeticFusedSpineBinder.annotation G H false Zero n E A B0 X Z mh run) as ann.
 pose proof (ArithmeticFusedIndexedFormationChildren.domain G F0 v rule f X C ann) as hd.
 pose proof (ArithmeticFusedIndexedFormationChildren.range G F0 v rule f z X Z C bs ch run) as hc.
 pose proof (and_left _ _ _ ch) as stc. pose (vc:=ArithmeticFusedZeroFrameLift.child z n D X).
 pose proof (ArithmeticFusedIndexedFormationRows.bounds G F0 z k G0 A n D E X bs ch (ArithmeticFusedFramedSetup.data_bound setup)) as bc.
 assert (norm0:forall v' k' G' t u,derives G (ArithmeticFusedZeroFrameSyntax.state F0 v' k' G')->derives G (replaced H Zero (v' 12) (v' 14) t u)->derives G (norm H (v' 12) u)) by
 (intros; eapply ArithmeticFusedIndexedFormationRows.image_normal;[exact (ArithmeticFusedZeroStructuralInputs.fixed C)|eassumption|eassumption]).
 pose proof (norm0 v k G0 A X (ArithmeticFusedZeroStructuralInputs.frame C) ann) as nx. pose proof (norm0 vc (Succ k) (ext G0 A) B0 Z stc (and_left _ _ _ hc)) as nz.
 pose proof (norm0 v k G0 (sort a) (sort a) (ArithmeticFusedZeroStructuralInputs.frame C) (and_left _ _ _ (and_right _ _ _ hd))) as na.
 pose proof (norm0 vc (Succ k) (ext G0 A) (sort b) (sort b) stc (and_left _ _ _ (and_right _ _ _ hc))) as nb.
 assert (high0:forall n0 u,derives G (norm H n0 u)->derives G (Le u (normal_bound H))) by
 (intros n0 u hn;apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n0;u] 1 hn)).
 assert (sH:derives G (Le (normal_bound H) ww)) by (eapply transitive;[apply successor_right,reflexive|
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact (ArithmeticFusedFramedSetup.span setup)]]).
 assert (bn:derives G (Le n (normal_bound H))) by (apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;X] 0 nx)).
 assert (bx:derives G (Le X ww)) by (eapply transitive;[exact (high0 n X nx)|exact sH]).
 assert (xs:derives G (Le X seed)) by (eapply transitive;[exact bx|eapply transitive;[apply width_code|exact (ArithmeticFusedFramedSetup.code_seed setup)]]).
 assert (dex:derives G (Le d N)) by (eapply transitive;[apply successor_right,reflexive|exact depth]).
 assert (up_top:derives G (Le (Succ g) top)) by (eapply left_equality;[apply arithmetic,addition_successor|apply ArithmeticAdditionOrder.right_monotone;exact depth]).
 assert (fund:derives G (ArithmeticFusedFramedRows.B.L.room q seed g)) by (eapply ArithmeticFusedFramedRows.B.L.room_at;[apply ArithmeticAdditionOrder.right_monotone;exact dex|exact (ArithmeticFusedFramedSetup.grade_room setup)]).
 assert (form:derives G (typing (ArithmeticFusedFutureEntry.readout q) n D X (sort a))).
 { change (derives G (fact (ArithmeticFusedFramedRows.R.Q.out_aux q) (Succ (ArithmeticFusedFramedRows.R.Q.out_aux_bound q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [n;D;X;sort a])).
   pose proof (ArithmeticFusedFramedRowsDispatch.size _ _ _ ready) as sz;pose proof (ArithmeticFusedFramedRowsDispatch.table _ _ _ ready) as tb;cbn [fst snd] in sz,tb;fold q in sz,tb;rewrite <-sz,<-tb;field (and_right _ _ _ (and_right _ _ _ hd)). }
 pose proof (ArithmeticFusedIndexedLiftActivate.child G F0 v z q (ArithmeticFusedFramedRows.R.root p) h (ArithmeticFusedFramedRows.R.price p) y seed g top k G0 A X a i
   (ArithmeticFusedFramedSetup.dst_size setup) (ArithmeticFusedFramedSetup.dst_table setup) (ArithmeticFusedFramedSetup.fixed_origin setup) mq (ArithmeticFusedZeroStructuralInputs.fixed C) (ArithmeticFusedZeroStructuralInputs.frame C) ch
   (ArithmeticFusedFramedSetup.normal_room setup) slots look fund (ArithmeticFusedFramedSetup.world_room setup) span (ArithmeticFusedFramedSetup.root_ok setup) (ArithmeticOrderDeductions.right_equality _ _ _ _ (symmetry _ _ _ left) ltac:(apply reflexive)) up_top xs ann form (ArithmeticFusedZeroStructuralInputs.source C ArithmeticFusedZeroStructuralInputs.DomainGrade)) as both.
 pose proof (ArithmeticFusedIndexedFormationRows.observe G F0 p v k G0 A (sort a) X (sort a) e d h (ArithmeticFusedZeroStructuralInputs.small C) (ArithmeticFusedZeroStructuralInputs.frame C)
  dom (ArithmeticFusedZeroStructuralInputs.annotation _ _ _ _ _ C) dex paid span look slots ann ltac:(field hd) ltac:(field (and_right _ _ _ (and_right _ _ _ hd)))) as vdom.
 assert (yr:derives G (Le y (ArithmeticFusedFramedRows.R.Q.amount q))) by (eapply transitive;[|exact span];eapply right_equality;[apply symmetry;exact left|apply ArithmeticDigitBounds.extend_left]).
 assert (ge:derives G (Eq (Succ g) (Add (ArithmeticFusedFramedRows.R.initial p) (Succ d)))) by (apply symmetry,arithmetic,addition_successor).
 pose proof (ArithmeticFusedIndexedFormationRows.observe G F0 p vc (Succ k) (ext G0 A) B0 (sort b) Z (sort b) e (Succ d) y bc stc cod
  (ArithmeticFusedZeroStructuralInputs.range _ _ _ _ _ C) depth (ArithmeticFusedIndexedReserve.remainder G N d e h y paid left) yr
  (grade_state _ q seed _ _ _ _ (and_left _ _ _ both) ge) (and_right _ _ _ both) ltac:(field hc) ltac:(field hc)
  ltac:(field (and_right _ _ _ (and_right _ _ _ hc)))) as vcod.
 assert (low:forall op args,derives G (fact (syntax_table O0) (Succ (syntax_bound O0)) op args)->
  derives G (fact (ArithmeticFusedFramedRows.R.Q.src_original q) (Succ (ArithmeticFusedFramedRows.R.Q.src_bound q)) op args)) by (intros op args ok;eapply ArithmeticModelCarrier.original_fact;
  [exact (ArithmeticFusedFramedRowsDispatch.small _ _ _ ready)|exact (original_model _ _ (ArithmeticFusedZeroStructuralInputs.fixed C ArithmeticFusedZeroFrameLeaves.origin_model))|exact (ArithmeticTypingOffsetSetup.source_original _ _ mq)|exact ok]).
 assert (room:derives G (Le (Add (Succ n) e) ww)).
 { eapply transitive;[|exact (ArithmeticFusedFramedSetup.span setup)]. apply ArithmeticAdditionOrder.monotone;
   [apply ArithmeticSuccessorDeductions.successor_monotone;exact bn|eapply transitive;[|exact span];eapply transitive;[apply successor_right,reflexive|exact (ArithmeticFusedIndexedReserve.available G N d e h depth paid)]]. }
 assert (pr:derives G (Le (Add n e) ww)) by (eapply transitive;[apply ArithmeticAdditionOrder.left_monotone,successor_right,reflexive|exact room]).
 pose proof (and_right _ _ _ (ArithmeticFusedFramedSetup.normal_room setup)) as hq.
 pose proof (ArithmeticFusedFramedNormal.relative_normal G H q n X (ArithmeticFusedFramedSetup.normal_room setup) mh mq nx) as ax.
 pose proof (ArithmeticFusedFramedNormal.relative_normal G H q (Succ n) Z (ArithmeticFusedFramedSetup.normal_room setup) mh mq nz) as az.
 unfold observed;apply and_intro.
 - unfold ArithmeticFusedFramedLambdaAssembly.static,ArithmeticFusedIndexedProductAssembly.rates,ArithmeticFusedIndexedProductEdge.funding;repeat first [exact mq|exact fund|exact (ArithmeticFusedFramedSetup.quote_room setup)|
   exact (ArithmeticFusedFramedSetup.width_price setup)|exact (ArithmeticFusedFramedSetup.code_price setup)|exact (ArithmeticFusedFramedSetup.code_seed setup)|exact (ArithmeticFusedFramedSetup.head setup)|exact (ArithmeticFusedFramedSetup.scope_room setup)|exact (ArithmeticFusedFramedSetup.raw_room setup)|
   exact (low _ _ (ArithmeticFusedZeroStructuralInputs.source C ArithmeticFusedZeroStructuralInputs.DomainGrade))|exact (low _ _ (ArithmeticFusedZeroStructuralInputs.source C ArithmeticFusedZeroStructuralInputs.RangeGrade))|
   exact (transitive _ _ _ _ (high0 _ _ na) hq)|exact (transitive _ _ _ _ (high0 _ _ nb) hq)|apply and_intro].
 - apply and_intro.
   + unfold ArithmeticFusedIndexedProductAssembly.terms;repeat first [exact ax|exact bx|exact pr|exact look|
    exact (transitive _ _ _ _ (high0 _ _ nx) hq)|exact (transitive _ _ _ _ (high0 _ _ nz) hq)|exact (and_left _ _ _ both)|exact vdom|
    exact (grade_result G (ArithmeticFusedFramedRows.R.world p e) seed _ _ _ _ _ _ vcod (symmetry _ _ _ ge))|apply and_intro].
   + repeat first [exact az|exact (transitive _ _ _ _ (high0 _ _ nz) sH)|exact room|exact yr|exact (and_right _ _ _ both)|apply and_intro].
Defined.
End ArithmeticFusedFramedBinderRows.
Print Assumptions ArithmeticFusedFramedBinderRows.observe.
