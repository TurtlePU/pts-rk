(** Recover exact decodings and maxima at a receiver priced by the fields.
    The decoded natural is bounded by the physical numeral code itself. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticNaturalHeadRecovery ArithmeticNumericFiniteModel ArithmeticMaximumFunctionality
 ArithmeticGroundClauseConstruction ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticCallArguments ArithmeticTermTowerBounds ArithmeticEquality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).

Lemma decoded G W R c i (old:derives G(model W R(Succ W)))(num:derives G(row W R Natural[c;i])):
 derives G(Le i c).
Proof. exact(ArithmeticNumericFiniteModel.natural_value_bound _ _ _ _ _ old(and_left _ _ _ num)(and_right _ _ _ num)). Qed.
Lemma natural G W R U P b c i (old:derives G(model W R(Succ W)))(dst:derives G(model U P(Succ U)))
 (space:derives G(Le(it 64 b)U))(small:derives G(Le c b))(num:derives G(row W R Natural[c;i])):
 derives G(row U P Natural[c;i]).
Proof.
 apply(ArithmeticNaturalHeadRecovery.bounded G W R U P c i b old dst);[|exact num|exact small].
 pose proof(ArithmeticTermTowerBounds.expression_bound (invoke Natural[Var 0;Var 0])G(fun _=>b)b(fun _=>reflexive G b))as h.
 rewrite ArithmeticCallSyntax.invoke_subst in h. eapply transitive;[exact h|];eapply transitive;[|exact space].
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Local Lemma branch G U P b x y (right:bool)(dst:derives G(model U P(Succ U)))
 (space:derives G(Le(it 64 b)U))(sx:derives G(Le x b))(sy:derives G(Le y b))
 (cmp:derives G(if right then Le x y else Le y x)):
 derives G(row U P Maximum[x;y;if right then y else x]).
Proof.
 pose(a:=fun i:nat=>match i with 0=>x|_=>y end).
 assert(small:forall i,derives G(Le(a i)b))by(intros [|i];assumption).
 assert(top:derives G(Le(invoke Maximum[x;y;if right then y else x])U)).
 { pose proof(ArithmeticTermTowerBounds.expression_bound (invoke Maximum[Var 0;Var 1;if right then Var 1 else Var 0])G a b small)as h.
   rewrite ArithmeticCallSyntax.invoke_subst in h;destruct right.
   all: eapply transitive;[exact h|];eapply transitive;[|exact space];apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia. }
 pose(field:=fun i=>transitive _ _ _ _ (small i)(transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 64 G b)space)).
 destruct right;[eapply(ArithmeticGroundClauseConstruction.original_instance G maximum_right 64 U P a)|
  eapply(ArithmeticGroundClauseConstruction.original_instance G maximum_left 63 U P a)];
 first[reflexivity|exact dst|intros;apply field|apply eq_reflexivity|apply and_intro;[exact cmp|apply eq_reflexivity]|exact top].
Qed.
Theorem maximum G W R U P b x y r (old:derives G(model W R(Succ W)))(dst:derives G(model U P(Succ U)))
 (space:derives G(Le(it 64 b)U))(sx:derives G(Le x b))(sy:derives G(Le y b))(mx:derives G(row W R Maximum[x;y;r])):
 derives G(row U P Maximum[x;y;r]).
Proof.
 pose(v:=ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ old mx).
 pose(l:=and_left _ _ _ v);pose(h:=and_left _ _ _(and_right _ _ _ v)).
 eapply or_elim;[exact(and_right _ _ _(and_right _ _ _ v))| |].
 all: eapply(ArithmeticCallArguments.three_equal _ _ _ Maximum x y _ x y r);
 [apply eq_reflexivity|apply eq_reflexivity|apply symmetry;apply here|].
 - apply(branch _ U P b x y false);try(apply under;assumption).
   exact(right_equality _ _ _ _ (here _ _)(under _ _ _ h)).
 - apply(branch _ U P b x y true);try(apply under;assumption).
   exact(right_equality _ _ _ _ (here _ _)(under _ _ _ l)).
Qed.
Print Assumptions natural.
Print Assumptions maximum.
