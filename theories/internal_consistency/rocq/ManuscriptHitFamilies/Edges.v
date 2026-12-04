(** Lift a supplied signed proof or write reflexivity from equal erasures.
    All source fields are priced using the physical Code row. *)
From ManuscriptSourceSix Require Import ChurchCongruence.
From ManuscriptPassJoins Require PassErasure.
From ManuscriptArithmeticPass Require Workspace DegreeProgram.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews TypingRows.
From ManuscriptArithmeticEquations Require AgreementScope.
From ManuscriptErasureScope Require Scope.
From ManuscriptUntaggedEquality Require StagePrices SourceRoom.
From AgreementIntegration Require AgreementRebase.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticScopeConstructors
 ArithmeticBinaryConstructors ArithmeticCallArguments ArithmeticCallSyntax ArithmeticContextInsertionSyntax.
Import ListNotations StructuralCodes TypingProgram ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn := rename_term.
Local Abbreviation raw W R := (model W R(Succ W)).
Local Abbreviation six V H W R := (TypingProgram.model V R(Succ W)H).
Local Abbreviation sc W R n t := (fact R(Succ W) Scope[n;t]).
Local Abbreviation dummy := TypingProgram.dummy.

Inductive edge G V H n x y : Type :=
 | written p : derives G(SignedRows.row V H n p x y) -> edge G V H n x y
 | equal : derives G(Eq x y) -> edge G V H n x y.
Lemma move G J f V H n x y (m:moves G J f)(h:edge G V H n x y):
 edge J (rn f V)(rn f H)(rn f n)(rn f x)(rn f y).
Proof. destruct h as [p h|h];[apply(written _ _ _ _ _ _ (rn f p));pose proof(m _ h)as a;
 unfold SignedRows.row in a;rewrite fact_rename in a;exact a|apply equal, (m _ h)]. Qed.

Section Fixed.
Variables (G:list formula)(z V H W R U P S K:term).
Context (v:derives G(Le V z))(w:derives G(Le W z))
 (old:derives G(raw W R))(joint:derives G(six V H W R))(dst:derives G(raw U P))
 (src:derives G(six S K U P))(uw:derives G(Le(it 512 z)U))(sw:derives G(Le(it 512 z)S)).
Lemma before t (small:derives G(Le t z)) : derives G(Le t U).
Proof. exact(transitive _ _ _ _ small(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 512 _ _)uw)). Qed.
Lemma digits : derives G(Le(AgreementScope.scope_width 5)U).
Proof. eapply transitive;[apply SourceRoom.scope_digits|];eapply transitive;[|exact uw].
 apply ArithmeticTermTowerBounds.height_monotone;lia. Qed.
Lemma scoped n t x (code:derives G(erases V H n t x)):derives G(sc U P n x).
Proof.
 eapply(Scope.scope G V H W R U P joint old dst (before _ w));[|apply digits|exact code].
 unfold Workspace.price;eapply transitive;[apply ArithmeticTermTowerBounds.monotone,v|].
 eapply transitive;[|exact uw];apply ArithmeticTermTowerBounds.height_monotone;lia.
Qed.
Lemma abstraction n u w' D d (arg:derives G(erases V H n u w'))(body:derives G(erases V H(Succ n)D d)):
 derives G(sc U P n (TypingProgram.lam dummy d)).
Proof.
 pose(nd:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 arg)v).
 pose(dd:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 2 body)v).
 pose(a:=SignedRows.regs[n;d]).
 assert(fit:Workspace.small G a z)by(intros [|[|i]];cbn[a SignedRows.regs nth];first[exact nd|exact dd|destruct i;apply zero]).
 assert(space:derives G(Le(Workspace.price z)U)).
 { eapply transitive;[|exact uw];apply ArithmeticTermTowerBounds.height_monotone;lia. }
 eapply (ArithmeticScopeConstructors.node G ArithmeticBinaryConstructors.LamNode U P n dummy d dst).
 - eapply(ArithmeticScopeConstructors.leaf G false U P n (nc 2)(numeral 2) dst).
   + apply(AgreementScope.natural_row G 5 U P dst digits);vm_compute;lia.
   + apply eq_reflexivity.
   + eapply transitive;[|exact space].
     pose proof(Workspace.pay _ (invoke Scope[Var 0;dummy]) a _ ltac:(vm_compute;lia) fit)as paid.
     rewrite ArithmeticCallSyntax.invoke_subst in paid;exact paid.
 - exact(scoped _ _ _ body).
 - eapply transitive;[|exact space].
   pose proof(Workspace.pay _ (invoke Scope[Var 0;binary TLam dummy (Var 1)]) a _ ltac:(vm_compute;lia) fit)as paid.
   rewrite ArithmeticCallSyntax.invoke_subst in paid;cbn [map] in paid;rewrite ArithmeticContextInsertionSyntax.binary_subst in paid;exact paid.
Qed.
Theorem path n t x y (c:derives G(erases V H n t x))(h:edge G V H n x y):derives G(PassErasure.path S K n S x y).
Proof.
 destruct h as [p row|eq].
 - eapply PassErasure.written;exact(AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ old dst (before _ w) joint src
    (transitive _ _ _ _ v(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 512 _ _)sw)) row).
 - pose(nd:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 c)v).
   pose(xd:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 2 c)v).
   pose(a:=SignedRows.regs[n;x]).
   pose proof(Workspace.pay G (codes[Var 0;Var 1]) a z ltac:(vm_compute;lia)
    ltac:(intros [|[|i]];cbn[a SignedRows.regs nth];first[exact nd|exact xd|destruct i;apply zero]))as bill.
   rewrite TypingRows.codes_sub in bill.
   assert(fee:derives G(Le(SignedRows.price[n;x])S)).
   { eapply transitive;[|exact sw];change(derives G(Le(it 256(codes[n;x]))(it(256+256)z))).
     rewrite ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.monotone,bill. }
   pose(refl:=SignedRows.diagonal G S P _ K n x src (scoped _ _ _ c) fee).
   eapply PassErasure.written; eapply ArithmeticCallArguments.four_equal;
    [apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact eq|exact refl].
Qed.
End Fixed.
Print Assumptions path.
