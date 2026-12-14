(** A single bounded output exposes the bank and both witness codes, as
    well as the original observation obtained by firing lambda/application. *)
From Stdlib Require Import List Lia.
From ObserverExpansion Require Export Rows.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticClauseFormula.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation row V H := (fact H(Succ V)).
Local Abbreviation cell := (binary GExtend).
Local Abbreviation lam := (binary TLam).
Local Abbreviation app := (binary TApp).
Local Abbreviation absw := (unary CAbstraction).
Local Abbreviation rn := rename_term.
Definition parts V H a E A b u q xs db ds :=
 And(row V H Context[xs])(And(row V H Children[a;E;u;xs;ds])
 (And(observes V H a (cell E xs) b q db)
 (observes V H a E (app (lam A b) u) q (pair_term xs (pair_term(absw db) ds))))).
Definition expanded V H a E A b u q := ArithmeticBoundedQuantifierBlocks.exists_block 3 V
 (parts (up 3 V)(up 3 H)(up 3 a)(up 3 E)(up 3 A)(up 3 b)(up 3 u)(up 3 q)(Var 2)(Var 1)(Var 0)).
Lemma parts_ren V H a E A b u q xs db ds f:rename_formula f(parts V H a E A b u q xs db ds)=
 parts(rn f V)(rn f H)(rn f a)(rn f E)(rn f A)(rn f b)(rn f u)(rn f q)(rn f xs)(rn f db)(rn f ds).
Proof. unfold parts,observes;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma parts_sub V H a E A b u q xs db ds s:subst_formula s(parts V H a E A b u q xs db ds)=
 parts(subst_term s V)(subst_term s H)(subst_term s a)(subst_term s E)(subst_term s A)(subst_term s b)(subst_term s u)(subst_term s q)(subst_term s xs)(subst_term s db)(subst_term s ds).
Proof. unfold parts,observes;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma expanded_ren V H a E A b u q f:rename_formula f(expanded V H a E A b u q)=
 expanded(rn f V)(rn f H)(rn f a)(rn f E)(rn f A)(rn f b)(rn f u)(rn f q).
Proof. unfold expanded;rewrite ArithmeticBoundedClauseSyntax.block_rename,parts_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma bounded_output V H a E A b u q:bounded(expanded V H a E A b u q).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded;unfold parts,observes;repeat first[apply fact_bounded|apply bounded_and]. Qed.
Lemma write G V H a E A b u q xs db ds (h:derives G(parts V H a E A b u q xs db ds)):derives G(expanded V H a E A b u q).
Proof. unfold expanded;eapply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun i=>match i with 0=>ds|1=>db|_=>xs end)).
 - pose(arg:=and_left _ _ _ (and_right _ _ _ h)). pose(body0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ h))).
   intros [|[|i]] _;first[exact(within _ _ _ _ _ 4 arg)|exact(within _ _ _ _ _ 4 body0)|exact(within _ _ _ _ _ 3 arg)].
 - rewrite parts_sub,!ArithmeticLocalAssignments.assign_up;exact h.
Qed.
Lemma graft G V R m H C a E A b u q xs db ds (md:derives G(ObservationProgram.model V R m H))
 (price:room G V C)(fields:fits G C [a;E;A;b;u;q;xs;db;ds;lam A b;absw db])
 (dom:derives G(row V H Context[xs])) (bank:derives G(row V H Children[a;E;u;xs;ds]))
 (body0:derives G(observes V H a (cell E xs) b q db)):derives G(expanded V H a E A b u q).
Proof.
 Ltac fs h := cbn [fits];repeat split;
   first[exact tt|let rec pick n:=first[exact(field_at _ _ _ n h)|lazymatch n with 11=>fail 1|_=>pick (S n) end] in pick O].
 assert (fn:derives G(observes V H a E (lam A b)(pair_term xs q)(absw db))).
 { apply (Rows.abstraction G V R m H C md price);[fs fields|exact body0]. }
 eapply (write _ _ _ _ _ _ _ _ _ xs db ds). unfold parts;apply and_intro;[exact dom|].
 apply and_intro;[exact bank|apply and_intro;[exact body0|]].
 apply (Rows.application G V R m H C md price);[fs fields|exact dom|exact fn|exact bank].
Qed.
