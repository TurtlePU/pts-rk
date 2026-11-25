(** Obtain the dependent classifier readback from the literal operand and
    result histories and the observed product codomain. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets ArithmeticTypedSourceParallelContractum ArithmeticParallelPassBounds ArithmeticSelectedSourceHistories
 ArithmeticSourceModelWitnesses ArithmeticNeutralRawResult ArithmeticNeutralCommonSubstitutions ArithmeticNeutralCompletedSquare ArithmeticNeutralReadbackChildren ArithmeticNeutralSquarePackages
 ArithmeticNeutralSquarePrice ArithmeticNeutralClassifierReadback ArithmeticProjectedRawInput ArithmeticTermTowerBounds ArithmeticConstructedStandardReadbackSyntax ArithmeticTypedSourceTransfer.
Module ArithmeticNeutralDependentSquare.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation it:=iterate.
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation row:=ArithmeticNeutralCommonSubstitutions.row.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation pay:=ArithmeticNeutralSquarePrice.paid.
Local Abbreviation pkg:=ArithmeticConstructedStandardReadbackSyntax.package.
Local Abbreviation res:=ArithmeticNeutralClassifierReadback.receipt.
Local Abbreviation shr:=ArithmeticTypedSourceParallelContractum.shared.
Local Opaque iterate.
(** The original classifier read, self-read and pass history occupy the first
    nine fields. The remaining fields record the application and its projected
    codomain as selected in their two originating rules. *)
Definition facts P Q v q (p:nat->term):=And (conditions P)(And (conditions Q)(And (ready v q)
 (And (Le (syntax_bound P) v)(And (Le (normal_bound P) v)(And (Le (it 153 (normal_bound P)) v)
 (And (Le (it 3413 v)(syntax_bound Q))(And (Le (it 3413 v)(normal_bound Q))
 (And (read P (Succ(p 0))(p 2)(p 4)(p 3))(And (read P (p 0)(p 1)(p 5)(p 1))
 (And (seen v q (p 0)(p 15)(p 3)(p 1)(p 6)(p 7)(p 8))(And (nf Q (p 0)(p 7))
 (And (Le (Succ(p 0)) v)(And (Le (p 10) v)(And (Le (p 9) v)(And (Le (p 1) v)
 (And (pkg (p 16)(Succ(p 0))(p 13)(p 12))(pay (p 16)(it 1100 v)))))))))))))))))).
Lemma facts_ren P Q v q p f:rename_formula f (facts P Q v q p)=facts (rename_parameters f P)(rename_parameters f Q)(rn f v)(act f q)(act f p).
Proof. unfold facts;cbn [rename_formula];rewrite !conditions_rename,ArithmeticParallelPassBounds.ready_rename,!iterate_rename,!ArithmeticTypedSourcePackets.read_rename,ArithmeticSelectedSourceHistories.seen_ren,ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticConstructedStandardReadbackSyntax.package_rename,ArithmeticNeutralReadbackChildren.pay_ren,iterate_rename;reflexivity. Qed.
Record data G P Q v q p:=Data {
 established:derives G (facts P Q v q p);
 body_scope:sc G (Succ(Succ(p 0)))(p 10);
 arg_scope:sc G (Succ(p 0))(p 9);
 replacement_scope:sc G (p 0)(p 1);
 inner:row G v Substitute [Zero;p 9;p 10;p 2];
 shift:row G v Shift [Zero;p 1;p 14];
 body:row G v Substitute [Succ Zero;p 14;p 10;p 13]}.
Definition lift G P Q v q p J f (m:ext G J f)(D:data G P Q v q p):data J (rename_parameters f P)(rename_parameters f Q)(rn f v)(act f q)(act f p).
Proof. destruct D as [F S A X ii ss bb];constructor.
 - pose proof (m _ F) as z;rewrite facts_ren in z;exact z.
 - exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m S).
 - exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m A).
 - exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m X).
 - exact (ArithmeticNeutralCommonSubstitutions.move _ _ _ _ _ _ m ii).
 - exact (ArithmeticNeutralCommonSubstitutions.move _ _ _ _ _ _ m ss).
 - exact (ArithmeticNeutralCommonSubstitutions.move _ _ _ _ _ _ m bb).
Defined.
Definition receipt Q p:=res (syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q)(p 0)(p 11)(p 12)(p 7).
Lemma receipt_ren Q p f:rename_formula f (receipt Q p)=receipt (rename_parameters f Q)(act f p).
Proof. unfold receipt;rewrite ArithmeticNeutralClassifierReadback.receipt_ren;reflexivity. Qed.
Definition slots Q (p:nat->term) ar total ka kz i:=nth i [p 16;ka;kz;Zero;Zero;syntax_bound Q;syntax_table Q;normal_bound Q;normal_table Q;p 0;p 13;p 12;ar;p 11;total;p 7] Zero.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Definition finish G P Q v q p ar total ka kz (D:data G P Q v q p)
 (I:row G v Substitute [Zero;p 1;p 9;ar])(J:row G v Substitute [Zero;p 1;p 2;total])
 (A:derives G (pkg ka (p 0) ar (p 11)))(Z:derives G (pkg kz (p 0) total (p 7)))
 (FA:derives G (pay ka (it 1100 v)))(FZ:derives G (pay kz (it 1100 v))):derives G (receipt Q p).
Proof.
 destruct D as [F S U X raw shift0 body0];pose (s:=slots Q p ar total ka kz).
 eapply (ArithmeticNeutralCompletedSquare.receipt G s v (p 10)(p 9)(p 1)(p 14)(p 2));[exact S|exact U|exact X| |exact raw|exact J|exact shift0|exact body0|exact I| |].
 - unfold ArithmeticNeutralCommonSubstitutions.bounds;repeat apply and_intro;get F.
 - eapply ArithmeticNeutralCompletedSquare.pay_square;[exact (original_model G Q ltac:(get F))|exact (normal_model G Q ltac:(get F))|apply and_intro;get F|apply and_intro;[get F|apply and_intro;[exact FA|exact FZ]]].
 - apply and_intro;[get F|apply and_intro;[exact A|exact Z]].
Qed.
Definition at_total G P Q v q p ar total ka (D:data G P Q v q p)
 (I:row G v Substitute [Zero;p 1;p 9;ar])(A:derives G (pkg ka (p 0) ar (p 11)))(FA:derives G (pay ka (it 1100 v)))
 (V:ArithmeticProjectedRawInput.value G (normal_bound P)(p 0) Zero (p 1)(p 2) total):derives G (receipt Q p).
Proof.
 pose proof (established _ _ _ _ _ _ D) as F;destruct V as [R raw s scopeC value].
 pose (W:=it 153 (normal_bound P)).
 assert (next:derives G (ArithmeticTypedSourceParallelContractum.next (shr v q)(p 0)(p 3)(p 1)(p 8)(p 6)(p 7))) by (eapply and_right;exact (ltac:(get F):derives G (seen v q (p 0)(p 15)(p 3)(p 1)(p 6)(p 7)(p 8)))).
 pose proof (ArithmeticNeutralRawResult.result G P Q v q p W R total ltac:(get F) ltac:(get F) raw s ltac:(get F) ltac:(get F) ltac:(get F) next ltac:(get F) ltac:(get F) ltac:(get F) ltac:(get F)) as kz.
 eapply finish;[exact D|exact I|exists W,R;split;[split;[exact raw|eapply transitive;[get F|apply increasing]]|exact s]|exact A|eapply and_left;exact kz|exact FA|eapply and_right;exact kz].
Qed.
Definition at_argument G P Q v q p ar ka (D:data G P Q v q p)(I:row G v Substitute [Zero;p 1;p 9;ar])(A:derives G (pkg ka (p 0) ar (p 11)))(FA:derives G (pay ka (it 1100 v))):derives G (receipt Q p).
Proof.
 pose proof (established _ _ _ _ _ _ D) as F.
 eapply (ArithmeticNeutralRawResult.source G P (p 0)(p 1)(p 2)(p 4)(p 5)(p 3));[get F|get F|get F|].
 intros J g total m value;rewrite receipt_ren.
 eapply (at_total J (rename_parameters g P)(rename_parameters g Q)(rn g v)(act g q)(act g p)(rn g ar) total (rn g ka));[exact (lift _ _ _ _ _ _ _ _ m D)|exact (ArithmeticNeutralCommonSubstitutions.move _ _ _ _ _ _ m I)|pose proof (m _ A) as a;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename in a;exact a|pose proof (m _ FA) as fa;rewrite ArithmeticNeutralReadbackChildren.pay_ren,iterate_rename in fa;exact fa|exact value].
Qed.
Theorem square G P Q v q p q0 I (D:data G P Q v q p)(R:derives G (ready v q0))(H:derives G (seen v q0 (p 0)(p 15)(p 9)(p 1)(p 6)(p 11) I))
 (T:derives G (nf P (Succ(p 0))(p 9)))(X:derives G (nf P (p 0)(p 1)))(O:derives G (nf Q (p 0)(p 11))):derives G (receipt Q p).
Proof.
 pose proof (established _ _ _ _ _ _ D) as F.
 eapply (ArithmeticNeutralReadbackChildren.argument G P Q v q0 (p 0)(p 15)(p 9)(p 1)(p 6)(p 11) I);[get F|get F|exact R|exact T|exact X|exact O|exact H|get F|get F|eapply transitive;[apply successor_right,reflexive|get F]|].
 intros J g ar ka m raw a pay0;rewrite receipt_ren;exact (at_argument _ _ _ _ _ _ ar ka (lift _ _ _ _ _ _ _ _ m D) raw a pay0).
Qed.
End ArithmeticNeutralDependentSquare.
Print Assumptions ArithmeticNeutralDependentSquare.square.
