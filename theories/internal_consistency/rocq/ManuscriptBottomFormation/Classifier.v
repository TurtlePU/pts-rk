(** Read the canonical classifier at its literal original occurrence and in
    the very tag table used for elaborating the incoming derivation. *)
From Stdlib Require Import List.
From ManuscriptBottomFormation Require Import Original.
From ManuscriptArithmeticDecoration Require Import TagPackets.
From ManuscriptProbeEntry Require ProbeApplication ProbeRaw.
From ManuscriptArithmeticTyping Require HeadFacts.
From PTSrk.SelfConsistency Require Import ArithmeticDiscreteOrder ArithmeticTypedSourceTreeViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation z:=(nc 0). Local Abbreviation o:=(nc 1).
Local Abbreviation E:=HeadFacts.empty. Local Abbreviation D:=HeadFacts.probe_types.
Local Abbreviation U:=ProbeRaw.U. Local Abbreviation X:=ProbeRaw.fresh.
Definition regs_sort:=Original.regs[j1;z;E;z;t0].
Definition regs_var:=Original.regs[j3;o;D;z;t2].
Definition regs_product:=Original.regs[j4;z;E;U;X;z;z;t1;t3;U;SubjectTags.zero_sort;X;X].
Definition formed W R H:=And(fact R(Succ W)Tree[proof;j4])(And(fact R(Succ W)Natural[o;Succ Zero])
 (TagPackets.ready_formula W H proof ProbeApplication.bottom SubjectTags.zero_sort)).
Theorem from_models G W R H (raw:derives G(model W R(Succ W)))
 (tags:derives G(SubjectTags.model(Storage.ceiling W)H))(room:derives G(Le Original.width W)):
 derives G(formed W R H).
Proof.
 pose proof(Original.tree _ _ _ raw room)as rows.
 pose proof(and_left _ _ _ rows)as root. pose proof(and_right _ _ _ rows)as others.
 pose proof(and_right _ _ _ others)as kids.
 pose(one:=RuleStorage.seal G W H SubjectTags.sort_case regs_sort tags
  (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 0 (and_left _ _ _ kids))) tt).
 pose(two:=RuleStorage.seal G W H SubjectTags.variable_case regs_var tags
  (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 0 (and_right _ _ _ kids))) tt).
 pose proof(RuleStorage.seal G W H SubjectTags.product_case regs_product tags
  (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 0 root)) (one,two))as tagged.
 destruct tagged as [written full marks];apply and_intro;[exact root|apply and_intro;[exact(and_left _ _ _ others)|]].
 exact(and_intro _ _ _ written (and_intro _ _ _ full marks)).
Qed.
Print Assumptions from_models.
