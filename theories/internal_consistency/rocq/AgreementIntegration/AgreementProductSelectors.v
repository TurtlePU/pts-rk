(** Apply all four selector computations to the actual fields in two opened
    product erasures. Only scopes for the recursive erasures are needed.
    All tuple, shifted field and intermediate selector scopes are constructed. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticTermTowerBounds ArithmeticCallSyntax ArithmeticContextInsertionSyntax ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticShiftScope
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticPositiveMonotonicity ArithmeticRelativeModelCarrier ArithmeticModelCarrier ArithmeticRawSubstitutionModelSyntax.
From ManuscriptArithmeticEquations Require Import AgreementScope.
From ManuscriptArithmeticTyping Require Import TypingProgram ErasureFunctionViews.
From ManuscriptArithmeticPass Require Workspace.
From AgreementIntegration Require Import AgreementProductView AgreementApplicationResult AgreementApplicationBudget AgreementSelectorEvaluation
 AgreementSelectorScope AgreementSelectorPath AgreementSelectorTails AgreementChurchSelector AgreementSymbolicProjection AgreementSelectorBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation picked:=AgreementChurchSelector.result.
Local Abbreviation sel:=AgreementChurchSelector.selector.
Definition slots n v i:=nth i [n;v 7;v 8;v 11;v 12;v 10] Zero.
Section End.
Variables (G:list formula)(U H O T B S W R V K n a b A D L:term)(v:nat->term)(f:field_id).
Context (P:product_view G U T(Succ O)H n a b A D L v)
 (src:derives G(model O T(Succ O)))(small:derives G(model B S(Succ B)))(large:derives G(model W R(Succ W)))
 (out:derives G(TypingProgram.model V R(Succ W)K))(ob:derives G(Le O B))(bw:derives G(Le B W))
 (alloc:derives G(Le(Workspace.price(Add U O))B))(base:derives G(Le(scope_width 5)B))
 (replacement:derives G(Le(ArithmeticRawSubstitutionModelSyntax.target B)W))(space:derives G(Le(tier 11 W)V))
 (dom:derives G(scope S B n(v 9)))(cod:derives G(scope S B(Succ n)(v 10))).
Local Definition p:=slots n v.
Local Definition localize op xs:=ArithmeticModelCarrier.original_fact G O B T S op xs ob src small.
Local Definition numA:=localize _ _ (domain_high _ _ _ _ _ _ _ _ _ _ _ _ P).
Local Definition numB:=localize _ _ (codomain_high _ _ _ _ _ _ _ _ _ _ _ _ P).
Local Definition sx:=localize _ _ (shifted_domain _ _ _ _ _ _ _ _ _ _ _ _ P).
Local Definition sy:=localize _ _ (shifted_codomain _ _ _ _ _ _ _ _ _ _ _ _ P).
Local Definition bounded_slots:Workspace.small G p(Add U O).
Proof.
 pose(C:=domain_row _ _ _ _ _ _ _ _ _ _ _ _ P);pose(F:=codomain_bound _ _ _ _ _ _ _ _ _ _ _ _ P).
 pose(A0:=domain_high _ _ _ _ _ _ _ _ _ _ _ _ P);pose(B0:=codomain_high _ _ _ _ _ _ _ _ _ _ _ _ P);
 pose(X:=shifted_domain _ _ _ _ _ _ _ _ _ _ _ _ P);pose(Y:=shifted_codomain _ _ _ _ _ _ _ _ _ _ _ _ P).
 intros [|[|[|[|[|[|[|i]]]]]]];cbn [p slots nth];first[apply zero|
 eapply transitive;[exact(field _ _ _ _ _ 0 C)|apply ArithmeticAdditionCancellation.extend_right]|
 eapply transitive;[exact F|apply ArithmeticAdditionCancellation.extend_right]|
 eapply transitive;[first[exact(field _ _ _ _ _ 0 A0)|exact(field _ _ _ _ _ 0 B0)|exact(field _ _ _ _ _ 2 X)|exact(field _ _ _ _ _ 2 Y)]|apply ArithmeticDigitBounds.extend_left]].
Qed.
Local Definition addr k t:=AgreementSelectorScope.head G B (Add U O) p bounded_slots alloc k t.
Local Abbreviation atp:=(subst_term p).
Local Definition sc_app k t u (h:ArithmeticTermTowerBounds.height(invoke Scope[k;ap t u])<=256)
 (l:derives G(scope_at B S p k t))(r:derives G(scope_at B S p k u)):derives G(scope_at B S p k(ap t u)).
Proof.
 pose(add:=addr _ _ h);unfold scope_at,ap in add|-*;rewrite ArithmeticContextInsertionSyntax.binary_subst in add|-*.
 exact(ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.AppNode _ _ _ _ _ small l r add).
Qed.
Local Definition at_num i (h:code_size(encode_nat i)<=5):derives G(natrow S B i):=natural_row G 5 B S small base i h.
Local Ltac cost:=vm_compute;lia.
Local Ltac num:=first [exact numA|exact numB|
 match goal with |-derives _ (fact _ _ Natural [subst_term _ (nc ?i);_])=>
 unfold nc;rewrite subst_lit;exact(at_num i ltac:(vm_compute;lia)) end].
Local Ltac synth:=first[exact cod|assumption|
 apply(sc_lam G B S (Add U O) p small bounded_slots alloc);[cost|synth|synth]|
 apply sc_app;[cost|synth|synth]|
 eapply(sc_leaf G B S (Add U O) p small bounded_slots alloc _ false);[cost|num|apply eq_reflexivity]|
 eapply(sc_leaf G B S (Add U O) p small bounded_slots alloc _ true);[cost|num|repeat apply ArithmeticSuccessorDeductions.successor_monotone;apply zero]].
Local Definition abs_scope:derives G(scope S B n(lam dummy(v 10))).
Proof. change (derives G(scope_at B S p (Var 0)(lam dummy(Var 5))));synth. Qed.
Local Definition whole_scope:derives G(scope S B n(church v)).
Proof.
 pose(X:=ArithmeticShiftScope.scope_shift G B S n Zero (v 9)(v 11) small dom sx (addr (Succ(Var 0))(Var 3)ltac:(cost))).
 pose(Y:=ArithmeticShiftScope.scope_shift G B S n Zero (lam dummy(v 10))(v 12) small abs_scope sy (addr (Succ(Var 0))(Var 4)ltac:(cost))).
 change (derives G(scope_at B S p (Var 0)(pi_code(Var 1)(Var 2)(Var 3)(Var 4)))).
 synth.
Qed.
Definition selected_value:=picked f(v 7)(v 8)(v 9)(lam dummy(v 10)).
Local Definition payregs:Workspace.small G(AgreementSelectorScope.frame n(v 7)(v 8)(v 11))(Add U O).
Proof. intros [|[|[|[|[|i]]]]];first[exact(bounded_slots 0)|exact(bounded_slots 1)|exact(bounded_slots 2)|exact(bounded_slots 3)|apply zero]. Qed.
Theorem evaluated:paid G V K W 11 Tree n(ap(church v)(sel f))selected_value.
Proof.
 eapply(AgreementSelectorScope.projection G B S W R V K (Add U O) n (v 7)(v 8) _ _ (v 11)(v 12)(v 9)(lam dummy(v 10)) f
 small large out bw replacement space payregs alloc base numA numB).
 all:first[exact whole_scope|exact dom|exact abs_scope|
 eapply(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ bw small large);first[exact sx|exact sy]].
Qed.
End End.
Print Assumptions evaluated.
