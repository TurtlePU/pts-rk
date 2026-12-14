(** Invert the literal normalized application typing. A normal operand reads
    to itself, so its actual code occurs in the recovered codomain substitution. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornSyntax ArithmeticFactTransport
 ArithmeticTypingInversion ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedSourcePackets ArithmeticSourceModelWitnesses ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticNormalReadIdentity.
Module ArithmeticNormalizedApplicationOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ren:=ArithmeticHereditaryNormalSetup.rename_parameters.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation app:=(binary TApp).
Local Abbreviation exd:=(binary GExtend).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation typ:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation nat0 P a i:=(fact (syntax_table P)(Succ(syntax_bound P)) Natural [a;i]).
Local Abbreviation sub P x c s:=(fact (syntax_table P)(Succ(syntax_bound P)) Substitute [Zero;x;c;s]).
Local Abbreviation ty:=ArithmeticNormalizedProgram.Typing.
Local Abbreviation nf:=ArithmeticNormalizedProgram.Normal.
Local Abbreviation rd:=ArithmeticNormalizedProgram.ReadN.
Local Abbreviation slot:=ArithmeticNormalizedProgram.slot.
Local Abbreviation rule:=ArithmeticNormalizedProgram.typing_application.
Local Abbreviation inv:=ArithmeticRelativeHornArguments.argument.
Local Abbreviation recp:=ArithmeticRelativeHornArguments.recursive_premise.
Local Abbreviation extp:=ArithmeticRelativeHornArguments.external_premise.
Local Ltac fields:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition parts P n D f a C U B ca av cb bv t h b:=And (typ P n D f (pi U B)) (And (typ P n D a U)
 (And (typ P n D U (srt ca))(And (typ P (Succ n)(exd D U) B (srt cb))
 (And (typ P n D C (srt cb)) (And (norm P n C)(And (read P n a b a) (And (sub P a B t) (And (read P n t h C)(And (nat0 P ca av)(nat0 P cb bv)))))))))).
Lemma parts_ren P n D f a C U B ca av cb bv t h b g:rename_formula g (parts P n D f a C U B ca av cb bv t h b)=parts (ren g P)(rn g n)(rn g D)(rn g f)(rn g a)(rn g C)(rn g U)(rn g B)(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g t)(rn g h)(rn g b).
Proof. unfold parts;cbn [rename_formula];rewrite !ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename,ArithmeticHereditaryNormalSyntax.normal_rename,!ArithmeticTypedSourcePackets.read_rename,!fact_rename;reflexivity. Qed.
Theorem observe G P n D f a C X (M:derives G (conditions P)) (T:derives G (typ P n D (app f a) C)) (N:derives G (norm P n a))
 (go:forall J g U B ca av cb bv t h b,ext G J g->derives J (parts (ren g P)(rn g n)(rn g D)(rn g f)(rn g a)(rn g C) U B ca av cb bv t h b)->derives J (rename_formula g X)):derives G X.
Proof.
 pose (W:=normal_bound P);pose (R:=syntax_table P);pose (m:=Succ(syntax_bound P));pose (A:=normal_table P).
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticTypingInversion.typing_invert G TApp W R m A (Succ W) n D _ C (normal_model _ _ M) T)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,raise.
 match goal with |-derives (?H::?K) _=>
 pose (g:=fun i=>15+i);pose (move:=ArithmeticSourceModelWitnesses.under_block 15 G W H);
 let hd:=constr:([Var 0;Var 1;app (Var 2)(Var 3);Var 6]) in let xs:=constr:([n;D;app f a;C]) in
 pose proof (inv (H::K) rule R m A (Succ W)(slot ty) hd xs 0 eq_refl (here K H)) as nn;
 pose proof (inv (H::K) rule R m A (Succ W)(slot ty) hd xs 1 eq_refl (here K H)) as dd;
 pose proof (inv (H::K) rule R m A (Succ W)(slot ty) hd xs 2 eq_refl (here K H)) as shape;
 pose proof (inv (H::K) rule R m A (Succ W)(slot ty) hd xs 3 eq_refl (here K H)) as cz end.
 cbn [nth] in shape;unfold up in shape;rewrite ArithmeticBinaryConstructors.binary_rename in shape;pose proof (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ shape) as ff;pose proof (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ shape) as aa.
 pose (node:=ArithmeticNormalizedProgram.query ty [n;D;app f a;C]).
 match goal with |-derives (?B::?K) _=>pose (K0:=B::K);pose (here0:=here K B) end.
 pose proof (recp K0 rule R m A (Succ W) node 0 (slot ty) [Var 0;Var 1;Var 2;pi (Var 4)(Var 5)] ltac:(cbn;lia) eq_refl here0) as tf.
 pose proof (recp K0 rule R m A (Succ W) node 1 (slot ty) [Var 0;Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl here0) as ta.
 pose proof (recp K0 rule R m A (Succ W) node 3 (slot ty) [Var 0;Var 1;Var 4;srt (Var 9)] ltac:(cbn;lia) eq_refl here0) as tu.
 pose proof (recp K0 rule R m A (Succ W) node 4 (slot ty) [Succ(Var 0);exd (Var 1)(Var 4);Var 5;srt (Var 11)] ltac:(cbn;lia) eq_refl here0) as tb.
 pose proof (recp K0 rule R m A (Succ W) node 5 (slot ty) [Var 0;Var 1;Var 6;srt (Var 11)] ltac:(cbn;lia) eq_refl here0) as tc.
 pose proof (recp K0 rule R m A (Succ W) node 6 (slot nf) [Var 0;Var 6] ltac:(cbn;lia) eq_refl here0) as nc.
 pose proof (recp K0 rule R m A (Succ W) node 7 (slot rd) [Var 0;Var 3;Var 7;Var 8] ltac:(cbn;lia) eq_refl here0) as ra.
 pose proof (recp K0 rule R m A (Succ W) node 8 (slot rd) [Var 0;Var 14;Var 13;Var 6] ltac:(cbn;lia) eq_refl here0) as rc.
 pose proof (extp K0 rule R m A (Succ W) node 0 Natural [Var 9;Var 10] ltac:(cbn;lia) eq_refl here0) as nca.
 pose proof (extp K0 rule R m A (Succ W) node 1 Natural [Var 11;Var 12] ltac:(cbn;lia) eq_refl here0) as ncb.
 pose proof (extp K0 rule R m A (Succ W) node 2 Substitute [Zero;Var 8;Var 5;Var 14] ltac:(cbn;lia) eq_refl here0) as sa.
 pose proof (move _ N) as na;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in na.
 pose proof (move _ M) as mm;rewrite conditions_rename in mm.
 assert (ar:derives K0 (read (ren g P)(rn g n)(rn g a)(Var 7)(Var 8))) by (eapply ArithmeticFactTransport.transport;[|exact ra];fields).
 assert (reverse:derives K0 (Eq (Var 8)(rn g a))) by (apply symmetry;eapply (ArithmeticNormalReadIdentity.readback_identity _ true);[exact (normal_model _ _ mm)|exact na|exact ar]).
 assert (sn:derives K0 (Eq (Succ(Var 0))(Succ(rn g n)))) by (apply successor;exact nn).
 assert (ed:derives K0 (Eq (exd (Var 1)(Var 4))(exd (rn g D)(Var 4)))) by (apply ArithmeticBinaryConstructors.binary_equal;[exact dd|apply eq_reflexivity]).
 eapply (go _ g (Var 4)(Var 5)(Var 9)(Var 10)(Var 11)(Var 12)(Var 14)(Var 13)(Var 7) move).
 unfold parts.
 apply and_intro;[solve [eapply ArithmeticFactTransport.transport;[|exact tf];fields]|].
 apply and_intro;[solve [eapply ArithmeticFactTransport.transport;[|exact ta];fields]|].
 apply and_intro;[solve [eapply ArithmeticFactTransport.transport;[|exact tu];fields]|].
 apply and_intro;[solve [eapply ArithmeticFactTransport.transport;[|exact tb];fields]|].
 apply and_intro;[solve [eapply ArithmeticFactTransport.transport;[|exact tc];fields]|].
 apply and_intro;[solve [eapply ArithmeticFactTransport.transport;[|exact nc];fields]|].
 apply and_intro;[solve [eapply ArithmeticFactTransport.transport;[|exact ra];fields]|].
 apply and_intro;[solve [eapply ArithmeticFactTransport.transport;[|exact sa];fields]|].
 apply and_intro;[solve [eapply ArithmeticFactTransport.transport;[|exact rc];fields]|].
 apply and_intro;assumption.
Qed.
End ArithmeticNormalizedApplicationOrigin.
Print Assumptions ArithmeticNormalizedApplicationOrigin.observe.
