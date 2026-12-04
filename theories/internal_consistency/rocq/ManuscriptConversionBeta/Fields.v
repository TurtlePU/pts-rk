(** Install the contraction on the exact fields recovered from the cut.
    The original substitution-interchange square computes the target. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticScopeViews ArithmeticScopeCarrier ArithmeticTermTowerBounds ArithmeticSubstitutionScope ArithmeticEquality.
From ManuscriptPassOutputs Require DeletedApplication.
From ManuscriptArithmeticTyping Require Import TypingViews TypingProgram.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptPassPreservation Require EquationStorage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptSourceSix Require SignedRows.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptConversionBeta Require Price.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation sub C S k z t x:=(fact S(Succ C)Substitute[k;z;t;x]).
Local Abbreviation sc C S n t:=(fact S(Succ C)Scope[n;t]).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation red:=SignedRows.redex.
Local Abbreviation key:=SignedRows.contraction.
Local Abbreviation Q:=Double.ceiling.
Theorem write G C S W R V H n k z A b u t x y ar br ur l d h
 (src:derives G(model C S(Succ C)))(dst:derives G(model W R(Succ W)))(joint:derives G(TypingProgram.model V R(Succ W)H))
 (cut:derives G(Le k n))(operand:derives G(sc C S n z))(original:derives G(sc C S(Succ n)(red A b u)))
 (beta:derives G(sub C S Zero u b t))(left:derives G(sub C S k z(red A b u)x))(right:derives G(sub C S k z t y))
 (rw:derives G(Le(it 153 C)W))(tv:derives G(Le(Workspace.price C)V))
 (shape:derives G(Eq x(red ar br ur)))(lift:derives G(fact S(Succ C)Shift[Zero;z;l]))
 (ann:derives G(sub C S k z A ar))(body:derives G(sub C S(Succ k)l b br))(arg:derives G(sub C S k z u ur))
 (active:derives G(Le z(Q d)))(old:derives G(Le(key A b u)(Q h))):
 (derives G(sub W R Zero ur br y)*derives G(fact H(Succ V)Context[n;key ar br ur;x;y])*
  derives G(Le(key ar br ur)(Q(Double.score d h))))%type.
Proof.
 pose(ext:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode C S(Succ n)_ _ src original).
 pose(fn:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.LamNode C S(Succ n)A b src(and_left _ _ _ ext)).
 assert(diag:derives G(DeletedApplication.diagram C S n k z u b t ur br l y)).
 { unfold DeletedApplication.diagram;repeat first[assumption|exact(and_right _ _ _ fn)|exact(and_right _ _ _ ext)|apply and_intro]. }
 pose(regs:=SignedRows.regs[n;ar;br;ur;y]).
 assert(sm:Workspace.small G regs C).
 { intros [|[|[|[|[|i]]]]];cbn [regs SignedRows.regs nth];
   first[exact(Workspace.field _ _ _ _ _ 0 operand)|exact(Workspace.field _ _ _ _ _ 3 ann)|
   exact(Workspace.field _ _ _ _ _ 3 body)|exact(Workspace.field _ _ _ _ _ 3 arg)|
   exact(Workspace.field _ _ _ _ _ 3 right)|destruct i;apply zero]. }
 pose(square:=DeletedApplication.square G C S W R n k z u b t ur br l y C diag dst(sm 0)(sm 3)(sm 2)rw).
 pose proof(ArithmeticTermTowerBounds.expression_bound(ArithmeticScopeCarrier.scope_limit(Var 0))G(fun _=>C)C
   (fun _=>reflexive _ _))as fee;rewrite ArithmeticScopeCarrier.scope_limit_subst in fee.
 assert(fit:derives G(Le(ArithmeticScopeCarrier.scope_limit C)W)).
 { eapply transitive;[exact fee|];eapply transitive;[|exact rw];apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia. }
 pose(sz:=ArithmeticScopeCarrier.lift_fact _ _ _ _ _ Scope _ fit src dst operand).
 pose(sx:=ArithmeticSubstitutionScope.scope_substitute _ _ _ _ _ _ _ _ _ _ fit src dst cut original sz left).
 assert(scoped:derives G(sc W R n(red ar br ur))).
 { eapply(ArithmeticFactTransport.transport _ _ _ _ [n;x]);[exact(eq_reflexivity _ _,(shape,tt))|exact sx]. }
 pose(app:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode W R n _ _ dst scoped).
 pose(lam:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.LamNode W R n ar br dst(and_left _ _ _ app)).
 pose(edge:=EquationStorage.store G V R(Succ W)H C EquationProgram.contract regs joint sm tv
   (eq_reflexivity _ _)(and_intro _ _ _ (and_left _ _ _ lam)(and_intro _ _ _ (and_right _ _ _ lam)
   (and_intro _ _ _ (and_right _ _ _ app)(and_intro _ _ _ square(eq_reflexivity _ _)))))).
 split;[split;[exact square|]|exact(Price.accepted _ _ _ _ _ _ _ _ _ _ _ _ _ _ src lift ann body arg active old)].
 eapply(ArithmeticFactTransport.transport _ _ _ _ [n;key ar br ur;red ar br ur;y]);
 [exact(eq_reflexivity _ _,(eq_reflexivity _ _,(symmetry _ _ _ shape,(eq_reflexivity _ _,tt))))|exact(fst edge)].
Qed.
Print Assumptions write.
