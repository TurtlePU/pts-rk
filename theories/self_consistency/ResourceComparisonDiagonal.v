(** Independent diagonal traversal of the actual old Zip program.  The
    Boolean is always Compare x x z; it is not an answer stored in a field.
    Only literal atom/pair computations introduce this evidence. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceComparisonOperations.
Import ListNotations.
Module ResourceComparisonDiagonal.
Import CommonCodes Core Structural.
Import ResourceComparisonOperations.ResourceComparisonOperations.

Definition diagonal_indices := [(0,C);(2,Zip(NVar 0)(NVar 0))].
Definition diagonal_predicate := npis diagonal_indices(NSort 4).
Definition AtD x z := napps(NVar 600)[x;z].
Definition diagonal_atom_case t := AtD(NClosed(BC.atom t))
  (AtomZip t(NClosed(BC.atom t))).
Definition diagonal_pair_data := [(601,C);(602,C);
  (603,Zip(NVar 601)(NVar 601));(604,Zip(NVar 602)(NVar 602))].
Definition diagonal_pair_conclusion := AtD(BC.Node(NVar 601)(NVar 602))
  (PairZip(NVar 601)(NVar 602)(NVar 601)(NVar 602)(NVar 603)(NVar 604)).
Definition diagonal_pair_case := npis(diagonal_pair_data++
  [(605,AtD(NVar 601)(NVar 603));(606,AtD(NVar 602)(NVar 604))])
  diagonal_pair_conclusion.
Definition diagonal_fields := [(600,diagonal_predicate)]++
  map(fun t=>(700+IC.tag_number t,diagonal_atom_case t))IC.tags++
  [(800,diagonal_pair_case)].
Definition diagonal_type := close(npis diagonal_indices(NSort 6))eq_refl.
Definition diagonal := close(nlams diagonal_indices
  (npis diagonal_fields(AtD(NVar 0)(NVar 2))))eq_refl.
Definition Diagonal x z := napps(NClosed diagonal)[x;z].
Definition Result x z := Compare x x z.

Theorem diagonal_type_sorted : Typed ε diagonal_type(𝓤 5).
Proof. RkCheck.certify_with 1024. Qed.
Theorem diagonal_sorted : Typed ε diagonal diagonal_type.
Proof. RkCheck.certify_with 4096. Qed.

Definition use_diagonal h := napps h([NVar 600]++
  map(fun t=>NVar(700+IC.tag_number t))IC.tags++[NVar 800]).
Definition diagonal_atom_type t := close
  (Diagonal(NClosed(BC.atom t))(AtomZip t(NClosed(BC.atom t))))
  (ltac:(destruct t;reflexivity)).
Definition diagonal_atom t := close(nlams diagonal_fields
  (NVar(700+IC.tag_number t)))(ltac:(destruct t;reflexivity)).
Definition diagonal_pair_args := diagonal_pair_data++
  [(605,Diagonal(NVar 601)(NVar 603));(606,Diagonal(NVar 602)(NVar 604))].
Definition diagonal_pair_type := close(npis diagonal_pair_args
  (Diagonal(BC.Node(NVar 601)(NVar 602))
    (PairZip(NVar 601)(NVar 602)(NVar 601)(NVar 602)(NVar 603)(NVar 604))))eq_refl.
Definition diagonal_pair := close(nlams(diagonal_pair_args++diagonal_fields)
  (napps(NVar 800)[NVar 601;NVar 602;NVar 603;NVar 604;
    use_diagonal(NVar 605);use_diagonal(NVar 606)]))eq_refl.

End ResourceComparisonDiagonal.
Print Assumptions ResourceComparisonDiagonal.diagonal_sorted.
