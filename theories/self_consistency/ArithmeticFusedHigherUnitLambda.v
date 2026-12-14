(** A terminal function of grade at most one has a zero-grade domain.
    Its application to a typed normal operand has a normal ordinary
    contractum even when that operand is a lambda. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticDiscreteOrder ArithmeticOrderDeductions
 ArithmeticFusedHigherLambdaDescent ArithmeticFusedHigherNeutralRaw ArithmeticGuardedArgumentEndpoint ArithmeticGuardedArgumentSelection ArithmeticTypedModelSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticSourceBinderOffsets ArithmeticFusedOuterSourceSelect ArithmeticSourceModelWitnesses ArithmeticFusedZeroFrameWitnesses
 ArithmeticFusedZeroFrameProvider ArithmeticDomainSyntax.
Module ArithmeticFusedHigherUnitLambda.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation arg:=ArithmeticSourceBinderOffsets.input. Local Abbreviation work:=ArithmeticFusedOuterSourceSelect.work. Local Abbreviation lam:=(binary TLam).
Local Abbreviation size:=ArithmeticGuardedArgumentSelection.size. Local Abbreviation guarded:=ArithmeticGuardedArgumentEndpoint.input.
Local Abbreviation raw N b U x:=(ArithmeticCheckerFacts.fact (syntax_table N)(Succ(syntax_bound N)) Substitute [Zero;U;b;x]).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].
Definition low_input G P n D A U a av t C c (src:derives G (arg P n D U A a av))(rows:derives G (work true P n D A t C c))
 (low:derives G (Le av Zero)):derives G (guarded P n D A U a av t C c).
Proof.
 apply and_intro;[field src|apply and_intro;[exact (and_left _ _ _ src)|apply and_intro;[field src|apply and_intro]]].
 - apply imp_intro,under;exact low.
 - apply and_intro;[apply and_intro;field rows|exact (and_left _ _ _ rows)].
Defined.
Definition choose_guarded G P n D A U a av t C c X (mp:derives G (conditions P))(orig:derives G (guarded P n D A U a av t C c))
 (use:forall J f N x,mv G J f->derives J (conditions N)->derives J (raw N (rn f t)(rn f U)x)->
 derives J (nf N (rn f n)x)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticSourceModelWitnesses.with_model G (size P n D A t C U c));intros J f R F T E move _ _ _ _ m.
 pose proof (move _ mp) as m1;rewrite conditions_rename in m1.
 pose proof (move _ orig) as o1;rewrite ArithmeticGuardedArgumentEndpoint.input_ren in o1.
 pose (out:=ArithmeticFusedHigherNeutralRaw.at_destination J _ _ _ _ _ _ _ _ _ _ _ m1 m
 ltac:(rewrite <-ArithmeticGuardedArgumentSelection.size_ren;apply and_intro;[apply ArithmeticTypedModelSyntax.syntax_cover|apply and_intro;[apply ArithmeticOrderDeductions.reflexive|apply ArithmeticTypedModelSyntax.normal_cover]]) o1).
 eapply ex_elim;[exact out|]. match goal with |-derives (?H::?K) _=>pose (lift:=ArithmeticSourceModelWitnesses.under_binder J H);pose (row:=and_right _ _ _ (here K H)) end.
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp. pose proof (lift _ m) as mn;rewrite conditions_rename in mn.
 eapply (use _ (fun i=>S(f i)) _ (Var 0)(ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ move lift));[exact mn| |].
 - rewrite <-(ArithmeticEquality.rename_term_comp U S f),<-(ArithmeticEquality.rename_term_comp t S f);exact (and_left _ _ _ row).
 - rewrite <-(ArithmeticEquality.rename_term_comp n S f);exact (and_right _ _ _ row).
Defined.
Theorem choose G P n D V T s r A t U X (mp:derives G (conditions P))(src:derives G (arg P n D V T s r))(low:derives G (Le r (Succ Zero)))
 (head:derives G (Eq V (lam A t)))(ty:derives G (ArithmeticTypedEnvironmentSyntax.typing P n D U A))(nu:derives G (nf P n U))
 (use:forall J f N x,mv G J f->derives J (conditions N)->derives J (raw N (rn f t)(rn f U)x)->
 derives J (nf N (rn f n)x)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply ArithmeticFusedHigherLambdaDescent.open_call;[exact mp|exact src|exact head|exact ty|exact nu|].
 intros J f C a av c cv move _ input grades _ rows.
 pose proof (move _ mp) as model;rewrite conditions_rename in model.
 pose (lo:=ArithmeticDiscreteOrder.reflects J av Zero (ArithmeticOrderDeductions.transitive J _ _ _ (and_left _ _ _ grades)(move _ low))).
 eapply choose_guarded;[exact model|exact (low_input J _ _ _ _ _ _ _ _ _ _ input rows lo)|].
 intros K g N x lift m sub normal;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticEquality.rename_term_comp in normal.
 eapply (use K (fun i=>g(f i)) N x (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ move lift));[exact m| |exact normal].
 rewrite <-(ArithmeticEquality.rename_term_comp U g f),<-(ArithmeticEquality.rename_term_comp t g f);exact sub.
Qed.
End ArithmeticFusedHigherUnitLambda.
Print Assumptions ArithmeticFusedHigherUnitLambda.choose.
