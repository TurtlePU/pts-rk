(** Actual EA introduction of every original Substitute clause. Code,
    numeral, binder-link and new-head guards are preserved literally. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerRules ArithmeticCheckerFacts
  ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticGroundClauseConstruction
  ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors ArithmeticFactTransport.
Module ArithmeticSubstitutionConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerRules.ArithmeticCheckerRules ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant
  ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticGroundClauseConstruction.ArithmeticGroundClauseConstruction
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors.ArithmeticSubstitutionBinaryConstructors.
Definition leaf_tag (variable:bool):=if variable then TVar else TSort.
Definition leaf_clause (variable:bool):=if variable then subst_below else subst_sort.
Definition condition (variable:bool) k i:=if variable then Le (Succ i) k else Eq Zero Zero.
Definition copy G variable W T k v a i (HM:derives G (model W T (Succ W)))
  (HV:derives G (fact T (Succ W) Code [v])) (HN:derives G (fact T (Succ W) Natural [a;i]))
  (HG:derives G (condition variable k i))
  (HB:derives G (Le (invoke Substitute [k;v;unary (leaf_tag variable) a;unary (leaf_tag variable) a]) W)) :
  derives G (fact T (Succ W) Substitute [k;v;unary (leaf_tag variable) a;unary (leaf_tag variable) a]).
Proof.
  eapply (original_instance G (leaf_clause variable) (if variable then 55 else 54) W T
    (fun z=>match z with 0=>k|1=>v|2=>a|_=>i end));
    [destruct variable;reflexivity|exact HM| |destruct variable;apply eq_reflexivity| | |exact HB].
  - intros [|[|[|[|z]]]] Hz;try (destruct variable;cbn in Hz;exfalso;lia).
    + eapply transitive;[exact (call_field G Substitute [k;v;unary (leaf_tag variable) a;unary (leaf_tag variable) a] 0)|exact HB].
    + apply reflects;exact (field_bound G T (Succ W) Code [v] 0 HV).
    + apply reflects;exact (field_bound G T (Succ W) Natural [a;i] 0 HN).
    + apply reflects;exact (field_bound G T (Succ W) Natural [a;i] 1 HN).
  - destruct variable;[apply and_intro;[exact HG|apply eq_reflexivity]|apply eq_reflexivity].
  - destruct variable;change (derives G (And (inst (invoke Code [v]) (predicate T (Succ W)))
      (And (inst (invoke Natural [a;i]) (predicate T (Succ W))) (Eq Zero Zero))));
      rewrite !predicate_inst;apply and_intro;first [exact HV|apply and_intro;[exact HN|apply eq_reflexivity]].
Defined.
Definition selected G W T k v a (HM:derives G (model W T (Succ W)))
  (HV:derives G (fact T (Succ W) Code [v])) (HN:derives G (fact T (Succ W) Natural [a;k]))
  (HB:derives G (Le (invoke Substitute [k;v;unary TVar a;v]) W)) :
  derives G (fact T (Succ W) Substitute [k;v;unary TVar a;v]).
Proof.
  eapply (original_instance G subst_selected 56 W T (fun z=>match z with 0=>k|1=>v|_=>a end));
    [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity| |exact HB].
  - intros [|[|[|z]]] Hz;try (cbn in Hz;exfalso;lia);apply reflects;
      first [exact (field_bound G T (Succ W) Natural [a;k] 1 HN)|
        exact (field_bound G T (Succ W) Code [v] 0 HV)|exact (field_bound G T (Succ W) Natural [a;k] 0 HN)].
  - change (derives G (And (inst (invoke Code [v]) (predicate T (Succ W)))
      (And (inst (invoke Natural [a;k]) (predicate T (Succ W))) (Eq Zero Zero)))).
    rewrite !predicate_inst;apply and_intro;[exact HV|apply and_intro;[exact HN|apply eq_reflexivity]].
Defined.
Definition above G W T k v a i b (HM:derives G (model W T (Succ W)))
  (HV:derives G (fact T (Succ W) Code [v])) (HN:derives G (fact T (Succ W) Natural [a;Succ i]))
  (HS:derives G (fact T (Succ W) Natural [b;i])) (HG:derives G (Le k i))
  (HB:derives G (Le (invoke Substitute [k;v;unary TVar a;unary TVar b]) W)) :
  derives G (fact T (Succ W) Substitute [k;v;unary TVar a;unary TVar b]).
Proof.
  eapply (original_instance G subst_above 57 W T (fun z=>match z with 0=>k|1=>v|2=>a|3=>b|_=>i end));
    [reflexivity|exact HM| |apply eq_reflexivity|apply and_intro;[exact HG|apply eq_reflexivity]| |exact HB].
  - intros [|[|[|[|[|z]]]]] Hz;try (cbn in Hz;exfalso;lia).
    + eapply transitive;[exact (call_field G Substitute [k;v;unary TVar a;unary TVar b] 0)|exact HB].
    + apply reflects;exact (field_bound G T (Succ W) Code [v] 0 HV).
    + apply reflects;exact (field_bound G T (Succ W) Natural [a;Succ i] 0 HN).
    + apply reflects;exact (field_bound G T (Succ W) Natural [b;i] 0 HS).
    + apply reflects;exact (field_bound G T (Succ W) Natural [b;i] 1 HS).
  - change (derives G (And (inst (invoke Code [v]) (predicate T (Succ W)))
      (And (inst (invoke Natural [a;Succ i]) (predicate T (Succ W)))
        (And (inst (invoke Natural [b;i]) (predicate T (Succ W))) (Eq Zero Zero))))).
    rewrite !predicate_inst;apply and_intro;[exact HV|apply and_intro;[exact HN|apply and_intro;[exact HS|apply eq_reflexivity]]].
Defined.
Definition node G q W T k v vb a b x y (HM:derives G (model W T (Succ W)))
  (HV:derives G (link q T (Succ W) v vb))
  (HA:derives G (fact T (Succ W) Substitute [k;v;a;x]))
  (HB:derives G (fact T (Succ W) Substitute [next q k;vb;b;y]))
  (HC:derives G (Le (invoke Substitute [k;v;binary (tag q) a b;binary (tag q) x y]) W)) :
  derives G (fact T (Succ W) Substitute [k;v;binary (tag q) a b;binary (tag q) x y]).
Proof.
  eapply (original_instance G (clause q) (match q with PiNode=>58|LamNode=>59|AppNode=>60 end) W T
    (fun z=>match z with 0=>k|1=>v|2=>a|3=>b|4=>x|5=>y|_=>vb end));
    [destruct q;reflexivity|exact HM| |destruct q;apply eq_reflexivity|destruct q;apply eq_reflexivity| |exact HC].
  - intros [|[|[|[|[|[|[|z]]]]]]] Hz;try (destruct q;cbn in Hz;exfalso;lia);apply reflects;
      first [exact (field_bound G T (Succ W) Substitute [k;v;a;x] 0 HA)|
        exact (field_bound G T (Succ W) Substitute [k;v;a;x] 1 HA)|
        exact (field_bound G T (Succ W) Substitute [k;v;a;x] 2 HA)|
        exact (field_bound G T (Succ W) Substitute [next q k;vb;b;y] 2 HB)|
        exact (field_bound G T (Succ W) Substitute [k;v;a;x] 3 HA)|
        exact (field_bound G T (Succ W) Substitute [next q k;vb;b;y] 3 HB)|
        exact (field_bound G T (Succ W) Substitute [next q k;vb;b;y] 1 HB)].
  - destruct q;cbn [link next] in HV,HB.
    + change (derives G (And (inst (invoke Shift [Zero;v;vb]) (predicate T (Succ W)))
        (And (inst (invoke Substitute [k;v;a;x]) (predicate T (Succ W)))
          (And (inst (invoke Substitute [Succ k;vb;b;y]) (predicate T (Succ W))) (Eq Zero Zero))))).
      rewrite !predicate_inst;apply and_intro;[exact HV|apply and_intro;[exact HA|apply and_intro;[exact HB|apply eq_reflexivity]]].
    + change (derives G (And (inst (invoke Shift [Zero;v;vb]) (predicate T (Succ W)))
        (And (inst (invoke Substitute [k;v;a;x]) (predicate T (Succ W)))
          (And (inst (invoke Substitute [Succ k;vb;b;y]) (predicate T (Succ W))) (Eq Zero Zero))))).
      rewrite !predicate_inst;apply and_intro;[exact HV|apply and_intro;[exact HA|apply and_intro;[exact HB|apply eq_reflexivity]]].
    + change (derives G (And (inst (invoke Substitute [k;v;a;x]) (predicate T (Succ W)))
        (And (inst (invoke Substitute [k;v;b;y]) (predicate T (Succ W))) (Eq Zero Zero)))).
      rewrite !predicate_inst;apply and_intro;[exact HA|apply and_intro;[|apply eq_reflexivity]].
      eapply ArithmeticFactTransport.transport;[|exact HB].
      split;[apply eq_reflexivity|split;[apply symmetry;exact HV|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
End ArithmeticSubstitutionConstructors.
Print Assumptions ArithmeticSubstitutionConstructors.copy.
Print Assumptions ArithmeticSubstitutionConstructors.selected.
Print Assumptions ArithmeticSubstitutionConstructors.above.
Print Assumptions ArithmeticSubstitutionConstructors.node.
