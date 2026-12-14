(** Recover the ordinary shift at the retained binder from the offset on the
    selected full annotation. The scope follows from the original typing. *)
From Stdlib Require Import List.
From SourceInduction Require OriginalPackets.
From ManuscriptFullCutSyntax Require Donor.
From ManuscriptShiftSyntax Require Recover.
From ManuscriptShiftOlder Require Source.
From ManuscriptShiftComparison Require Offset.
From ManuscriptArithmeticDecoration Require TagInductionRules TagPackets Storage SubjectTags.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticTypedSourceTreeViews
 ArithmeticPairDeductions ArithmeticSuccessorDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R := (fact R(Succ W)).
Local Abbreviation raw W R := (model W R(Succ W)).
Local Abbreviation rn := rename_term.

Theorem at_depth G W R H P S X K Q T c d D x A n k full marks raised
 (src:derives G(raw W R))(tags:derives G(SubjectTags.model(Storage.ceiling W)H))
 (physical:derives G(raw P S))(offset:derives G(ArithmeticOffsetShiftProgram.model X S(Succ P)K(Succ X)))
 (dst:derives G(raw Q T))(room:derives G(Le(Offset.bill W)Q))
 (tree:derives G(row W R Tree[c;tj d D x A]))(level:derives G(row W R Natural[d;n]))
 (tag:derives G(SubjectTags.row(Storage.ceiling W)H c full marks))(cutoff:derives G(Le k n))
 (edge:derives G(ArithmeticOffsetShiftProgram.fact K(Succ X)k(Succ Zero)full raised)):
 derives G(row Q T Shift[k;full;raised]).
Proof.
 eapply(OriginalPackets.at_model G(Source.width W));intros J f U m _ scoped.
 rewrite Source.width_ren in scoped.
 pose proof(m _ src)as old;pose proof(m _ physical)as phys;pose proof(m _ dst)as dest;
 rewrite model_rename in old,phys,dest.
 pose proof(m _ tree)as tr;pose proof(m _ level)as dn;rewrite fact_rename in tr,dn;
 cbn [map rename_term]in tr;rewrite ArithmeticTypedSourceTreeViews.tj_rename in tr.
 pose proof(m _ tags)as tg;rewrite TagInductionRules.model_ren in tg.
 pose proof(m _ tag)as selected;unfold SubjectTags.row in selected;rewrite fact_rename in selected;
 cbn [map rename_term]in selected;rewrite TagPackets.ceiling_ren in selected.
 pose(sc:=Donor.scope _ _ _ _ _ _ _ _ _ _ _ _ _ _ old tg scoped(reflexive _ _)tr dn selected).
 pose proof(m _ offset)as graph;rewrite ArithmeticOffsetShiftProgram.model_rename in graph.
 pose proof(m _ edge)as path;rewrite ArithmeticOffsetShiftProgram.fact_rename in path.
 pose proof(m _ room)as fee;cbn [rename_formula]in fee;rewrite Offset.bill_ren in fee.
 assert(one:derives J(Le(Succ Zero)(Source.width(rn f W)))).
 { eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|apply ArithmeticPairDeductions.left_bound]. }
 pose(image:=Recover.from_scope _ _ _ _ _ _ _ _ _ _ _ _ _ _ scoped phys graph dest fee one(m _ cutoff)sc path).
 rewrite fact_rename.
 exact(imp_elim _ _ _ (and_right _ _ _(and_right _ _ _ image))(eq_reflexivity _ _)).
Qed.
Print Assumptions at_depth.
