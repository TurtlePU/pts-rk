(** Decompose a formed domain in the literal observer model. *)
From Stdlib Require Import List Lia.
From ObserverExpansion Require Export Rows.
From PTSrk.SelfConsistency Require Import ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornSyntax
 ArithmeticQuantifierBlocks ArithmeticHornProofs ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticHornProofs.ArithmeticHornProofs.
Local Abbreviation rn:=rename_term.
Local Abbreviation row V H := (fact H(Succ V)).
Definition selected:plan Context ObservationProgram.program [domain_nil;domain_cons].
Proof. cbn [ObservationProgram.program heads List.app];repeat first[apply done|apply keep|eapply discard;[reflexivity|discriminate|]]. Qed.
Theorem split_domain G V R m H xs Z (model0:derives G(ObservationProgram.model V R m H))
 (formed:derives G(row V H Context[xs]))
 (if_nil:forall J f,extends G J f->derives J(Eq (atom GEmpty)(rn f xs))->derives J(rename_formula f Z))
 (if_cons:forall J f q tail,extends G J f->derives J(Eq(pair_term q tail)(rn f xs))->
   derives J(row(rn f V)(rn f H)Scope[q])->derives J(row(rn f V)(rn f H) Context[tail])->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply (ObservationCases.cases_for _ _ selected);[exact model0|exact formed|].
 cbn [branches];split;[|split;[|exact tt]];unfold branch.
 - apply (if_nil _ _ (under_block _ G V _)).
   eapply (argument _ domain_nil _ _ _ _ Context [atom GEmpty] [xs] 0);[reflexivity|apply here].
 - apply (if_cons _ _ (Var 0)(Var 1)(under_block _ G V _)).
   + eapply (argument _ domain_cons _ _ _ _ Context [pair_term (Var 0)(Var 1)] [xs] 0);[reflexivity|apply here].
   + eapply (recursive_premise _ domain_cons R m H (Succ V) (invoke Context[xs]) 0 Scope[Var 0]);[cbn;lia|reflexivity|apply here].
   + eapply (recursive_premise _ domain_cons R m H (Succ V) (invoke Context[xs]) 1 Context[Var 1]);[cbn;lia|reflexivity|apply here].
Qed.
Definition forms:plan Scope ObservationProgram.program [form_ground;form_arrow].
Proof. cbn[program heads List.app];repeat first[apply done|apply keep|eapply discard;[reflexivity|discriminate|]]. Qed.
