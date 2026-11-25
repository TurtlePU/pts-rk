(** Construct the two literal sorted child sites. The target context for the
    codomain is proved well formed from the domain's resulting typing, readback
    normality, and the same source matrix's natural-number grade row. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceLeafPackets ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer ArithmeticTypingLocalConstructors ArithmeticFusedZeroBinderPrice
 ArithmeticTermTowerBounds ArithmeticCallSyntax ArithmeticCallBounds ArithmeticDiscreteOrder ArithmeticBinaryConstructors ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticShiftEnvelopes ArithmeticContextInsertionBounds ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicLambdaReturn ArithmeticFusedSymbolicProductSource
 ArithmeticFusedSymbolicRecursiveBinder ArithmeticFusedSymbolicProductReturn ArithmeticFusedSymbolicSortedSite ArithmeticFusedSymbolicRecursiveTyping ArithmeticTypingRowDescent.
Module ArithmeticFusedSymbolicSortedChildren.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation srt:=(unary TSort).
Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf. Local Abbreviation state:=ArithmeticFusedSymbolicSortedSite.state. Local Abbreviation result:=ArithmeticFusedSymbolicSortedSite.result.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation price:=ArithmeticFusedSymbolicLambdaReturn.price. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window. Local Abbreviation radius:=ArithmeticFusedSymbolicTargetWindow.radius. Local Abbreviation src:=ArithmeticFusedSymbolicRecursiveTyping.source.
Local Abbreviation cell:=ArithmeticFusedSymbolicRecursiveBinder.cell. Local Abbreviation kids:=ArithmeticFusedSymbolicRecursiveBinder.children. Local Abbreviation fields:=ArithmeticFusedSymbolicProductSource.fields.
Local Abbreviation xt:=(binary GExtend).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let x:=constr:(and_right _ _ _ h) in field x].
Definition slots j n C k U t g x h z r L D i:=nth i [j;n;C;k;U;t;g;x;h;z;r;L;D] Zero.
Definition left j n C k U A a r D (v:nat->term)L:=slots j n C k U A a (v 1)(v 3)(v 5) r L D.
Definition right j n C k A B b r D (v:nat->term)L:=slots j (Succ n)(xt C A)(Succ k)(v 0)B b(v 2)(v 4)(v 6)r L(xt D(v 5)).
Definition make G Q Z p j n C k U t g x h z r L D (fit:derives G (Le j(low Q)))(source:derives G (src Q j (Succ n)C t (srt g)))
 (op:derives G (cell Q p n k U t x h z r L))(w:derives G (win (normal_bound Q)C D))(wf0:derives G (wf Z n D)):
 derives G (state Q Z p (slots j n C k U t g x h z r L D)).
Proof. apply and_intro;[exact fit|apply and_intro;[exact source|apply and_intro;[exact (and_right _ _ _ op)|apply and_intro;assumption]]]. Defined.
Definition domain G Q Z p j n C k U A B T x h z r D a av b bv c cv v L K (fit:derives G (Le j(low Q)))
 (source:derives G (fields Q j (Succ n)C A B T a av b bv c cv))(ops:derives G (kids Q p false n k U A B x h z r v L K))
 (w:derives G (win (normal_bound Q) C D))(wf0:derives G (wf Z n D)):derives G (state Q Z p (left j n C k U A a r D v L)).
Proof. eapply make;[exact fit|field source|field ops|exact w|exact wf0]. Defined.
Definition extend_window G W C D A Y (w:derives G (win W C D))(cap:derives G (Le Y W)):derives G (win W (xt C A)(xt D Y)).
Proof. eapply (ArithmeticContextInsertionBounds.lifted G W W C A D Y);[apply reflexive|exact w|].
 apply ArithmeticShiftEnvelopes.input_envelope;eapply transitive;[exact cap|apply ArithmeticAdditionCancellation.extend_right]. Defined.
Definition wf_head n D A:=ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Wf [Succ n;xt D A].
Lemma wf_head_sub n D A f:subst_term f (wf_head n D A)=wf_head (subst_term f n)(subst_term f D)(subst_term f A).
Proof. unfold wf_head,ArithmeticNormalizedProgram.query;rewrite ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Definition wf_price G B n D Y (n0:derives G (Le n B))(d0:derives G (Le D B))(y0:derives G (Le Y B)):
 derives G (Le (wf_head n D Y)(iterate 256 B)).
Proof.
 pose (k:=height(wf_head(Var 0)(Var 1)(Var 2))). pose (args:=fun i=>nth i [n;D;Y] Zero).
 assert (bounds:forall i,derives G (Le (args i)B)) by (intros [|[|[|j]]];first [exact n0|exact d0|exact y0|destruct j;apply zero]).
 pose proof (expression_bound (wf_head(Var 0)(Var 1)(Var 2))G args B bounds) as sz;rewrite wf_head_sub in sz;
 eapply transitive;[exact sz|apply (height_monotone k 256);unfold k;vm_compute;repeat constructor]. Qed.
Definition codomain G Q Z p j n C k U A B T x h z r D a av b bv c cv v L K
 (mq:derives G (conditions Q))(mz:derives G (conditions Z))(incl:derives G (inc Q Z))(pay:derives G (price Q Z))(fit:derives G (Le j(low Q)))
 (source:derives G (fields Q j (Succ n)C A B T a av b bv c cv))(ops:derives G (kids Q p false n k U A B x h z r v L K))
 (w:derives G (win (normal_bound Q) C D))(dom:derives G (result Z (left j n C k U A a r D v L))):
 derives G (state Q Z p (right j n C k A B b r D v K)).
Proof.
 assert (left0:derives G (cell Q p n k U A(v 1)(v 3)(v 5) r L)) by field ops.
 pose (row:=and_left _ _ _ (and_right _ _ _ left0)). pose (rd:=and_right _ _ _ row).
 pose (readbound:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;v 1;v 3;v 5]i rd)).
 assert (orig:derives G (src Q j (Succ n)C A(srt a))) by field source.
 pose (ty0:=and_left _ _ _ (and_left _ _ _ orig)).
 pose (ctx:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [Succ n;C;A;srt a] 1 ty0)).
 pose (bc:=ArithmeticFusedSymbolicTargetWindow.bound G _ C D w ctx). pose (W:=normal_bound Q). pose (cap:=radius W).
 pose (y0:=readbound 3). pose (w1:=extend_window G W C D A(v 5)w y0).
 pose (normal:=ArithmeticFusedSymbolicProductReturn.normal G Q Z n k U A(v 1)(v 3)(v 5)mq mz incl pay row).
 pose (r0:=increasing 128 G W).
 assert (wf1:derives G (wf Z (Succ n)(xt D(v 5)))).
 { eapply (ArithmeticTypingLocalConstructors.wf_extension G _ _ _ _ n D (v 5)a av);[exact (normal_model _ _ mz)|exact (original_model _ _ mz)|exact dom|exact normal|
   eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ incl);field source|].
   eapply transitive;[exact (wf_price G cap n D(v 5)(transitive _ _ _ _ (readbound 0) r0) bc (transitive _ _ _ _ y0 r0))|exact (and_right _ _ _ pay)]. }
 eapply make;[exact fit|field source|field ops|exact w1|exact wf1].
Qed.
End ArithmeticFusedSymbolicSortedChildren.
Print Assumptions ArithmeticFusedSymbolicSortedChildren.codomain.
