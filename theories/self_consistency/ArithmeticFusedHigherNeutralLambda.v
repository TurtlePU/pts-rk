(** A terminal typed normal lambda and a typed normal non-lambda operand
    suffice to construct their actual raw, normal contractum. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedLambdaBody ArithmeticWorkerBodyParallelRoot ArithmeticFusedZeroHead ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport
 ArithmeticTypingInversion ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameProvider ArithmeticSourceModelWitnesses
 ArithmeticFusedOuterSourceSelect ArithmeticSourceBinderOffsets ArithmeticFusedHigherNeutralRaw ArithmeticDomainSyntax.
Module ArithmeticFusedHigherNeutralLambda.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation typing:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Abbreviation arg:=ArithmeticSourceBinderOffsets.input. Local Abbreviation work:=ArithmeticFusedOuterSourceSelect.work. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation nl:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Ltac moved mv d k rule:=pose proof (mv _ d) as k;rewrite rule in k.
Definition decompose G P n D ann t A C U X (mp:derives G (conditions P))(nt:derives G (nf P n (lam ann t)))(ty:derives G (typing P n D (lam ann t)(pi A C)))
 (nu:derives G (nf P n U))(tu:derives G (typing P n D U A))
 (use:forall J f a av c,mv G J f->derives J (arg (rename_parameters f P)(rn f n)(rn f D)(rn f U)(rn f A)a av)->
 derives J (work true (rename_parameters f P)(rn f n)(rn f D)(rn f A)(rn f t)(rn f C)c)->derives J (rename_formula f X)):derives G X.
Proof.
 pose (kids:=ArithmeticFusedZeroHead.children G P ArithmeticBinaryConstructors.LamNode n ann t mp nt).
 assert (na:derives G (nf P n ann)) by (exact (and_left _ _ _ kids)). assert (nb:derives G (nf P (Succ n)t)) by (exact (and_right _ _ _ kids)).
 pose (body:=ArithmeticTypedLambdaBody.body G (normal_bound P)(syntax_table P)(Succ(syntax_bound P))(normal_table P)n D ann t A C (normal_model _ _ mp) na ty).
 assert (domain:derives G (nf P n A)) by (eapply ArithmeticFactTransport.transport;[|exact na];split;[apply eq_reflexivity|split;[exact (and_left _ _ _ body)|exact tt]]).
 assert (bt:derives G (typing P (Succ n)(xt D A)t C)) by (exact (and_right _ _ _ body)). pose (nc:=ArithmeticWorkerBodyParallelRoot.codomain G P n D ann t A C mp ty).
 pose (V:=normal_bound P);pose (R:=syntax_table P);pose (m:=Succ (syntax_bound P));pose (T:=normal_table P).
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticTypingInversion.typing_invert G TLam V R m T (Succ V) n D _ (pi A C) (normal_model _ _ mp) ty)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?F::?K) _=>pose (move:=ArithmeticFusedZeroFrameWitnesses.raised 11 V G F);
 let J:=constr:(F::K) in let rule:=constr:(ArithmeticNormalizedProgram.typing_lambda) in
 let slot:=constr:(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) in
 let xs:=constr:([Var 0;Var 1;lam (Var 2) (Var 3);pi (Var 4) (Var 5)]) in let ys:=constr:([n;D;lam ann t;pi A C]) in
 let call:=constr:(ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing ys) in
 let args:=constr:(ArithmeticRelativeHornArguments.argument J rule R m T (Succ V) slot xs ys) in
 let rcl:=constr:(ArithmeticRelativeHornArguments.recursive_premise J rule R m T (Succ V) call) in
 let ext:=constr:(ArithmeticRelativeHornArguments.external_premise J rule R m T (Succ V) call) in
 pose proof (args 0 eq_refl (here _ _)) as en;pose proof (args 1 eq_refl (here _ _)) as ed;pose proof (args 3 eq_refl (here _ _)) as obj;
 pose proof (rcl 2 slot [Var 0;Var 1;Var 4;srt (Var 7)] ltac:(cbn;lia) eq_refl (here _ _)) as sd;
 pose proof (rcl 3 slot [Succ (Var 0);xt (Var 1) (Var 4);Var 5;srt (Var 9)] ltac:(cbn;lia) eq_refl (here _ _)) as sc;
 pose proof (ext 0 Natural [Var 7;Var 8] ltac:(cbn;lia) eq_refl (here _ _)) as num end.
 cbn [nth] in obj;unfold up in obj;rewrite ArithmeticBinaryConstructors.binary_rename in obj.
 pose (ea:=ArithmeticBinaryConstructors.binary_first _ TPi _ _ _ _ obj). pose (ec:=ArithmeticBinaryConstructors.binary_second _ TPi _ _ _ _ obj).
 moved move tu operand ArithmeticTypedEnvironmentSyntax.typing_rename;moved move nu normu ArithmeticHereditaryNormalSyntax.normal_rename;
 moved move domain norma ArithmeticHereditaryNormalSyntax.normal_rename;moved move nb normt ArithmeticHereditaryNormalSyntax.normal_rename;
 moved move bt typet ArithmeticTypedEnvironmentSyntax.typing_rename;moved move nc normc ArithmeticHereditaryNormalSyntax.normal_rename.
 rewrite ArithmeticBinaryConstructors.binary_rename in typet.
 eapply (use _ _ (Var 7)(Var 8)(Var 9));[exact move| |].
 - apply and_intro;[apply and_intro;assumption|apply and_intro;[apply and_intro;[|exact norma]|exact num]].
   eapply ArithmeticFactTransport.transport;[|exact sd];repeat first [split|apply eq_reflexivity|exact en|exact ed|exact ea|exact tt].
 - apply and_intro;[apply and_intro;[|exact normc]|apply and_intro;[exact normt|exact typet]].
   eapply ArithmeticFactTransport.transport;[|exact sc];split;[apply successor;exact en|split;[apply ArithmeticBinaryConstructors.binary_equal;[exact ed|exact ea]|split;[exact ec|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition run G P n D ann t A C U X (mp:derives G (conditions P))(norm:derives G (nf P n (lam ann t)))(ty:derives G (typing P n D (lam ann t)(pi A C)))
 (nu:derives G (nf P n U))(tu:derives G (typing P n D U A))(neutral:derives G (Not (nl U)))
 (use:forall J f N,mv G J f->derives J (conditions N)->derives J (ArithmeticFusedHigherNeutralRaw.result N (rn f n)(rn f U)(rn f t))->derives J (rename_formula f X)):
 derives G X.
Proof.
 eapply decompose;[exact mp|exact norm|exact ty|exact nu|exact tu|];intros J f a av c move input rows.
 moved move mp model conditions_rename;pose proof (move _ neutral) as no;unfold Not in no;cbn [rename_formula] in no;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in no.
 eapply ArithmeticFusedHigherNeutralRaw.run;[exact model|exact input|exact rows|exact no|].
 intros K g N lift mm rr;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite !ArithmeticEquality.rename_term_comp in rr.
 eapply (use K (fun i=>g(f i)) N (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ move lift));[exact mm|exact rr].
Defined.
Definition choose G P n D ann t A C U X (mp:derives G (conditions P))(norm:derives G (nf P n (lam ann t)))(ty:derives G (typing P n D (lam ann t)(pi A C)))
 (nu:derives G (nf P n U))(tu:derives G (typing P n D U A))(neutral:derives G (Not (nl U)))
 (use:forall J f N x,mv G J f->derives J (conditions N)->derives J (ArithmeticCheckerFacts.fact (syntax_table N)(Succ (syntax_bound N)) Substitute [Zero;rn f U;rn f t;x])->
 derives J (nf N (rn f n) x)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply run;[exact mp|exact norm|exact ty|exact nu|exact tu|exact neutral|]. intros J f N move m out.
 eapply ex_elim;[exact out|]. match goal with |-derives (?F::?K) _=>pose (lift:=ArithmeticSourceModelWitnesses.under_binder J F);pose (row:=and_right _ _ _ (here K F)) end.
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof (lift _ m) as mn;rewrite conditions_rename in mn.
 eapply (use _ (fun i=>S(f i)) (rename_parameters S N)(Var 0)(ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ move lift));[exact mn| |].
 - rewrite <-(ArithmeticEquality.rename_term_comp U S f),<-(ArithmeticEquality.rename_term_comp t S f);exact (and_left _ _ _ row).
 - rewrite <-(ArithmeticEquality.rename_term_comp n S f);exact (and_right _ _ _ row).
Defined.
End ArithmeticFusedHigherNeutralLambda.
Print Assumptions ArithmeticFusedHigherNeutralLambda.run.
Print Assumptions ArithmeticFusedHigherNeutralLambda.choose.
