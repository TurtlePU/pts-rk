(** Rebuild the literal copy and the new ranked occurrence on exactly the
    same recursively observed stamps. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData ArithmeticRankedSubstitutionAssembly ArithmeticRankedSubstitutionRequest ArithmeticStampCopyStorage ArithmeticStampCopyFrame ArithmeticStampCopyProgram ArithmeticStampCopyCases ArithmeticStampCopyResult.
Module ArithmeticStampCopyNodeRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData.ArithmeticRankedSubstitutionNodeData ArithmeticStampCopyStorage.ArithmeticStampCopyStorage.
Local Abbreviation rq:=ArithmeticRankedSubstitutionRequest.request.
Local Abbreviation row:=ArithmeticStampCopyResult.copied.
Local Abbreviation fs:=(nat->term).
Definition kind (binding bit:bool):=if binding then ArithmeticStampCopyProgram.Binder bit else ArithmeticStampCopyProgram.AppNode.
Definition slots (p s:fs) binding bit k l r (i:nat):=match i with 0=>p 11|1=>k|3=>s 2|4=>s 3|5=>s 4|6=>s 5|7=>grade (shape binding bit) s|8=>s 10|9=>l|10=>r|_=>Zero end.
Theorem combine G p binding bit s k j m x u a b l h r z (F:rq G p (shape binding bit) s k j m x u) (T:tables G p)
 (E:derives G (Eq u (binary (tag(node(shape binding bit))) a b)))
 (A:derives G (left p (shape binding bit) s m a l h)) (B:derives G (right p (shape binding bit) s m b r z))
 (L:derives G (row p k (s 2) (s 4) l)) (R:derives G (row p (next (node(shape binding bit)) k) (s 3) (s 5) r)):
 derives G (ArithmeticStampCopyFrame.target p (shape binding bit) s k m u).
Proof.
 assert (P:parts G p (shape binding bit) s m u a b l h r z) by (constructor;[exact (ArithmeticRankedSubstitutionRequest.node F)|exact (ArithmeticRankedSubstitutionRequest.cap F)|exact (ArithmeticRankedSubstitutionRequest.scope F)|exact E|exact A|exact B]).
 assert (new:concrete G p binding bit s m u l r) by (destruct binding;[exact (ArithmeticRankedSubstitutionAssembly.binder_at _ _ _ _ _ _ _ _ _ _ _ _ P)|exact (ArithmeticRankedSubstitutionAssembly.application_at _ _ _ _ _ _ _ _ _ _ _ _ P)]).
 eapply ArithmeticStampCopyResult.pack;[exact new|].
 assert (loc:forall i,i<ArithmeticRankedRedexCases.arity (shape binding bit)->derives G (Le (s i) (scalar p))) by (intros i e;exact (blocal _ _ _ _ _ _ _ _ _ F i e)).
 pose (bf:=bfield _ _ _ _ _ _ _ _ _ F).
 assert (lb:derives G (Le l (scalar p))) by (eapply bpayload;exact A).
 assert (rb:derives G (Le r (scalar p))) by (eapply bpayload;exact B).
 assert (nb:derives G (Le (rebuilt binding bit s l r) (scalar p))) by (eapply bpayload;exact new).
 assert (bs:forall i,i<ArithmeticStampCopyCases.arity (kind binding bit)->derives G (Le (slots p s binding bit k l r i) (scalar p))).
 { intros [|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]] e;cbn [slots];first [apply arg|exact (bcut _ _ _ _ _ _ _ _ _ F)|apply zero|exact (bf 4)|exact lb|exact rb|apply loc;destruct binding,bit;cbn;lia]. }
 pose proof (install G p (kind binding bit) (slots p s binding bit k l r) T bs (arg G p) (bcut _ _ _ _ _ _ _ _ _ F)) as add.
 destruct binding,bit;apply add;first [exact (bf 2)|exact (bf 3)|exact nb|apply eq_reflexivity|split;[exact L|exact R]].
Defined.
End ArithmeticStampCopyNodeRows.
Print Assumptions ArithmeticStampCopyNodeRows.combine.
