(** The actual unary shift above the new variable cancels a substitution
    of that same variable at zero, including beneath arbitrary binders. *)
From Stdlib Require Import List Lia.
From BinderConstruction Require Index Recover.
From SourceInduction Require OriginalPackets.
From ManuscriptCutOffset Require Price.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticScopeConstructors ArithmeticNumericConstructors ArithmeticShiftScope
 ArithmeticModelCarrier ArithmeticRawSubstitutionModelSyntax ArithmeticTermTowerBounds ArithmeticSuccessorDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation fresh:=(unary TVar(nc 0)).
Theorem named G W R Q S n x y (src:derives G(model W R(Succ W)))(dst:derives G(model Q S(Succ Q)))
 (room:le G(ArithmeticTermTowerBounds.iterate 1024 W)Q)
 (scope:derives G(row W R Scope[Succ n;x]))(sh:derives G(row W R Shift[Succ Zero;x;y])):
 derives G(row Q S Substitute[Zero;fresh;y;x]).
Proof.
 eapply(OriginalPackets.at_model G(Workspace.price W));intros J f M move _ mid;rewrite fact_rename;cbn [map rename_term].
 pose proof(move _ src)as old;rewrite model_rename in old.
 pose proof(move _ dst)as new;rewrite model_rename in new.
 pose proof(move _ scope)as sc;pose proof(move _ sh)as raised;rewrite fact_rename in sc,raised;cbn [map rename_term]in sc,raised.
 pose proof(move _ room)as fee;cbn [rename_formula]in fee;rewrite ArithmeticTermTowerBounds.iterate_rename in fee.
 set(w:=rename_term f W). change(derives J(model(Workspace.price w)M(Succ(Workspace.price w))))in mid.
 pose(price:=ArithmeticTermTowerBounds.increasing 256 J w).
 pose(copy:=fun k xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ k xs price old mid).
 pose(reg:=fun i=>nth i[rename_term f n;rename_term f y]Zero).
 assert(fit:Workspace.small J reg w).
 { intros [|[|i]];[exact(transitive _ _ _ _ (successor_right _ _ _ (reflexive _ _))(Workspace.field _ _ _ _ _ 0 sc))|
    exact(Workspace.field _ _ _ _ _ 2 raised)|destruct i;apply zero]. }
 pose(z:=ArithmeticNumericConstructors.zero _ _ _ mid(Workspace.pay J(invoke Natural[Zero;Zero])reg w ltac:(vm_compute;lia)fit)).
 pose(arg:=ArithmeticScopeConstructors.leaf J true _ M(Succ(rename_term f n))(nc 0)Zero mid z
    (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero _ _))(Workspace.pay J(invoke Scope[Succ(Var 0);fresh])reg w ltac:(vm_compute;lia)fit)).
 pose(body:=ArithmeticShiftScope.scope_shift J _ M(Succ(rename_term f n))(Succ Zero)(rename_term f x)(rename_term f y)mid(copy _ _ sc)(copy _ _ raised)
  (Workspace.pay J(invoke Scope[Succ(Succ(Var 0));Var 1])reg w ltac:(vm_compute;lia)fit)).
 pose(pq:=transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 256 1024 ltac:(lia) J w)fee).
 pose(zq:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ pq mid new z).
 apply(Recover.construct J(Workspace.price w)M _ _ (Succ(rename_term f n))Zero fresh _ _ mid new pq).
 - eapply transitive;[apply Price.compacted|];eapply transitive;[|exact fee].
   unfold Workspace.price;rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
 - exact(Index.put _ _ _ _ _ (nc 0)(eq_reflexivity _ _)zq).
 - exact arg.
 - exact body.
 - apply zero.
 - exact(copy _ _ raised).
Qed.
Print Assumptions named.
