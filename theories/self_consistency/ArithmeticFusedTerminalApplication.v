(** Terminal typing for an application whose neutral head and argument are
    captured entries. Both use the insertion of the actual application query. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetOrigin
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureInsertions ArithmeticFusedInsertionPaths ArithmeticFusedPathClosure
 ArithmeticFusedResidualObservation ArithmeticFusedCapturedSlots ArithmeticFusedFutureEntry ArithmeticFusedFutureModalApplications
 ArithmeticFusedFutureModalProducts ArithmeticFusedFutureModalWorld ArithmeticFusedFutureGuardedLeaves ArithmeticFusedFutureInsertionLeaves
 ArithmeticTypingOffsetCarrier ArithmeticDiscreteOrder.
Module ArithmeticFusedTerminalApplication.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation W:=ArithmeticFusedFutureGuardedWorld.parameters.
Local Abbreviation core:=ArithmeticFusedFutureGuardedWorld.core.
Local Abbreviation modal:=ArithmeticFusedFutureModalWorld.Retained.
Local Abbreviation all:=ArithmeticFusedFutureGuardedWorld.all.
Local Abbreviation ask:=ArithmeticFusedFutureGuardedWorld.possible.
Local Abbreviation src:=ArithmeticTypingOffsetParameters.src_bound.
Local Abbreviation hi:=ArithmeticFusedFutureEntry.readout.
Local Abbreviation app f u:=(binary StructuralCodes.TApp f u).
Local Abbreviation pi A B:=(binary StructuralCodes.TPi A B).
Local Abbreviation ext D A:=(binary StructuralCodes.GExtend D A).
Local Abbreviation sort a:=(unary StructuralCodes.TSort a).
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation valid P seed g n D x A:=(ArithmeticFusedResidualObservation.validity P seed g (node Zero n D x A)).
Local Abbreviation slots:=ArithmeticFusedCapturedSlots.slots.
Local Abbreviation rn:=rename_term.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].

Definition observe G P seed g n D t A d I k X y B (old:derives G (valid P seed g n D t A))
 (requested:derives G (ask P n D t A d I k X y B)):derives G (typing (hi (core P)) (Add n d) X y B).
Proof.
 assert (charge:derives G (Le (Add Zero d) (ArithmeticFusedFutureGuardedWorld.reach P))).
 { eapply left_equality with (s:=d);[apply ArithmeticEquality.symmetry,ArithmeticAdditionOrder.left_zero|field (and_left _ _ _ (and_left _ _ _ requested))]. }
 eapply (ArithmeticFusedResidualObservation.edge _ P seed g (node Zero n D t A) Zero n D t A d I k X y B);
 [exact old|apply ArithmeticFusedPathClosure.identity|exact charge|exact requested].
 exact (and_left _ _ _ (ArithmeticFusedInsertionPaths.edge G P Zero n D t A d I k X y B charge requested)).
Defined.

Definition terminal G P seed g n D t A (old:derives G (valid P seed g n D t A)):derives G (all P n D t A).
Proof.
 pose proof (push 6 (ArithmeticFusedFutureInsertions.box (core P)) G _ old) as ho;unfold raise in ho;
 rewrite ArithmeticFusedResidualObservation.validity_ren,ArithmeticFusedInsertionPaths.node_ren in ho.
 apply introduce,imp_intro.
 eapply (observe _ (ArithmeticFusedFutureGuardedWorld.up0 6 P) (up 6 seed) (up 6 g));
 [apply under;exact ho|apply here].
Defined.

Definition slot G K J P seed g n D E i t A (h:derives G (slots K J P seed g n D E))
 (entry:derives G (get K E i t)) (ty:derives G (typing J n D t A)):derives G (all P n D t A).
Proof. exact (terminal G P seed g n D t A (ArithmeticFusedCapturedSlots.use G K J P seed g n D E i t A h entry ty)). Defined.

(** Formation and readback fields which are independent of the two lookups.
    The arguments [s,qs] describe substitution into the open codomain. *)
Local Abbreviation full_nf P n A:=(fact (ArithmeticTypingOffsetParameters.src_aux P) (Succ (src P))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;A]).
Local Abbreviation rr P n A z B:=(fact (ArithmeticTypingOffsetParameters.src_aux P) (Succ (src P))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;A;z;B]).
Local Abbreviation st P u B s:=(fact (ArithmeticTypingOffsetParameters.src_original P) (Succ (src P)) Substitute [Zero;u;B;s]).
Local Abbreviation sc P n A:=(fact (ArithmeticTypingOffsetParameters.scope_table P) (Succ (ArithmeticTypingOffsetParameters.scope_bound P)) Scope [n;A]).
Local Abbreviation cx P n D:=(fact (ArithmeticTypingOffsetParameters.scope_table P) (Succ (ArithmeticTypingOffsetParameters.scope_bound P)) Context [n;D]).
Local Abbreviation grd P a i:=(fact (ArithmeticTypingOffsetParameters.src_original P) (Succ (src P)) Natural [a;i]).
Local Abbreviation low:=ArithmeticTypingOffsetOrigin.origin.
Local Abbreviation cert:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation pd:=ArithmeticFusedFutureModalProducts.domain.
Local Abbreviation pc:=ArithmeticFusedFutureModalProducts.codomain.

Definition fields P n D u A B C a av b bv q qu:=And (pd (modal P) n D A a av q)
 (And (pc (modal P) n D A B b bv) (And (all P n D C (sort b)) (And (full_nf (core P) n C)
 (And (rr (core P) n u qu u) (And (sc (core P) n (pi A B)) (sc (core P) (Succ n) B)))))).
Definition from_origins G P n D u A B C a av b bv q qu (model:derives G (cert (core P)))
 (dom:derives G (low (core P) n D A (sort a))) (cod:derives G (low (core P) (Succ n) (ext D A) B (sort b)))
 (result_type:derives G (low (core P) n D C (sort b)))
 (depth:derives G (Le n (ArithmeticFusedFutureGuardedWorld.price P))) (size:derives G (Le A (ArithmeticFusedFutureGuardedWorld.price P)))
 (domain_nf:derives G (full_nf (core P) n A)) (classifier_nf:derives G (full_nf (core P) n C))
 (domain_read:derives G (rr (core P) n A q A)) (arg_read:derives G (rr (core P) n u qu u))
 (a_grade:derives G (grd (core P) a av)) (b_grade:derives G (grd (core P) b bv))
 (product_scope:derives G (sc (core P) n (pi A B))):
 derives G (fields P n D u A B C a av b bv q qu).
Proof.
 assert (observe_low:forall m X x T,derives G (low (core P) m X x T)->derives G (all P m X x T)).
 { intros m X x T ty;apply ArithmeticFusedFutureGuardedLeaves.restrict.
   exact (ArithmeticFusedFutureInsertionLeaves.original G _ m X x T model ty). }
 assert (grade_size:forall m X x T,derives G (low (core P) m X x T)->derives G (Le T (src (core P)))).
 { intros m X x T ty;apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ _ [m;X;x;T] 3 ty). }
 destruct P as [P root reach price];cbn [core] in *.
 apply and_intro;[|apply and_intro;[|apply and_intro;[exact (observe_low _ _ _ _ result_type)|apply and_intro;[exact classifier_nf|]]]].
 - apply and_intro;[apply and_intro;assumption|apply and_intro;[exact (ArithmeticTypingOffsetCarrier.typed_context _ _ _ _ _ _ model dom)|]].
   apply and_intro;[exact (ArithmeticTypingOffsetCarrier.typed_context _ _ _ _ _ _ model cod)|].
   apply and_intro;[exact domain_nf|apply and_intro;[exact domain_read|apply and_intro;[exact a_grade|]]].
   apply and_intro;[exact (grade_size _ _ _ _ dom)|exact (observe_low _ _ _ _ dom)].
 - apply and_intro;[exact b_grade|apply and_intro;[exact (grade_size _ _ _ _ cod)|exact (observe_low _ _ _ _ cod)]].
 - apply and_intro;[exact arg_read|apply and_intro;[exact product_scope|exact (ArithmeticTypingOffsetCarrier.typed_subject _ _ _ _ _ _ model cod)]].
Defined.

Definition from_operands G P n D f u A B C a av b bv q qu s qs (model:derives G (cert (core P)))
 (tf:derives G (all P n D f (pi A B))) (tu:derives G (all P n D u A))
 (remaining:derives G (fields P n D u A B C a av b bv q qu))
 (substitution:derives G (st (core P) u B s)) (result_read:derives G (rr (core P) n s qs C)):
 derives G (all P n D (app f u) C).
Proof.
 destruct P as [P root reach price].
 eapply (ArithmeticFusedFutureModalApplications.application G (modal (ArithmeticFusedFutureGuardedWorld.Parameters P root reach price))
  n D f u A B C a av b bv q qu s qs);[exact model|].
 apply and_intro;[field remaining|apply and_intro;[field remaining|apply and_intro;[exact tf|apply and_intro;[exact tu|]]]].
 do 4 (apply and_intro;[first [exact result_read|field remaining]|]).
 apply and_intro;[exact substitution|apply and_intro;field remaining].
Defined.

Definition application G K J P seed g n D E i j f u A B C a av b bv q qu s qs
 (model:derives G (cert (core P))) (old:derives G (slots K J P seed g n D E))
 (function_slot:derives G (get K E i f)) (argument_slot:derives G (get K E j u))
 (function_ty:derives G (typing J n D f (pi A B))) (argument_ty:derives G (typing J n D u A))
 (remaining:derives G (fields P n D u A B C a av b bv q qu))
 (substitution:derives G (st (core P) u B s)) (result_read:derives G (rr (core P) n s qs C)):
 derives G (all P n D (app f u) C).
Proof.
 eapply (from_operands G P n D f u A B C a av b bv q qu s qs model);
 [exact (slot G K J P seed g n D E i f (pi A B) old function_slot function_ty)|
  exact (slot G K J P seed g n D E j u A old argument_slot argument_ty)|exact remaining|exact substitution|exact result_read].
Defined.
End ArithmeticFusedTerminalApplication.
Print Assumptions ArithmeticFusedTerminalApplication.slot.
Print Assumptions ArithmeticFusedTerminalApplication.from_origins.
Print Assumptions ArithmeticFusedTerminalApplication.application.
