(** The actual natural-ordinal carrier with its partial arithmetic graphs.
    An explicit natural anchor supplies the otherwise unused default value. *)
From Hw Require Import HSetoidSemantics HSetoidFacts HFullNatGraphs EARelationalSemantics.
Unset Implicit Arguments.

Definition hfs_natural_structure (M : h_setoid_structure) anchor (Hanchor : hss_nat M anchor) : ea_rel_structure :=
  {| er_carrier := {a : hs_carrier M | hss_nat M a};
     er_equality := fun a b => hs_equality M (proj1_sig a) (proj1_sig b);
     er_zero := fun a => hss_empty M (proj1_sig a);
     er_successor := fun a b => hss_successor M (proj1_sig a) (proj1_sig b);
     er_exponent := fun a b => hfg_exp M (proj1_sig a) (proj1_sig b);
     er_addition := fun a b c => hfg_add M (proj1_sig a) (proj1_sig b) (proj1_sig c);
     er_multiplication := fun a b c => hfg_mul M (proj1_sig a) (proj1_sig b) (proj1_sig c);
     er_order := fun a b => hs_membership M (proj1_sig a) (proj1_sig b) \/
       hs_equality M (proj1_sig a) (proj1_sig b);
     er_default := exist _ anchor Hanchor |}.

Definition hfs_project M anchor Hanchor
    (rho : er_valuation (hfs_natural_structure M anchor Hanchor)) : hs_valuation M :=
  fun i => proj1_sig (rho i).

Print Assumptions hfs_natural_structure.
