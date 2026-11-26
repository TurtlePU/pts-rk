(** A selected variable's actual classifier is the many-place shift of
    its declaration type. The variable typing and the declaration may
    use independently allocated observers. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticTypingLeafValues
 ArithmeticGreedyClassifierGrades ArithmeticRankStampVariableGrade ArithmeticSourceModelWitnesses ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetTransport
 ArithmeticTypingOffsetReamount ArithmeticOffsetContextData ArithmeticTypedOffsetPrefix ArithmeticIndexOffset ArithmeticRankStampOffsetGrade ArithmeticNormalizedProgram
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticSelectedDeclarationTransport ArithmeticFusedSymbolicOffsetRoot.
Module ArithmeticFusedPathDeclarationLookupOffset.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation srt:=(unary TSort). Local Abbreviation var:=(unary TVar).
Local Abbreviation raw Q op xs:=(fact(syntax_table Q)(Succ(syntax_bound Q))op xs). Local Abbreviation src:=ArithmeticSelectedDeclarationTransport.source.
Local Abbreviation dst F:=(ArithmeticFusedSymbolicOffsetRoot.target F Zero Zero). Local Abbreviation mods:=ArithmeticTypedSourceTransfer.models.
Local Abbreviation fp:=ArithmeticGreedyClassifierGrades.footprint. Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset. Local Abbreviation cond:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation ins F:=(ArithmeticOffsetContextData.insertion(O.insert_table F)(Succ(O.context_bound F))). Local Abbreviation seed F:=(ArithmeticOffsetContextData.seed(O.contexts F)).
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac take m h law:=let v:=fresh in pose proof(m _ h)as v;rewrite law in v;cbn[map rename_term]in v;rewrite ?ArithmeticArgumentPruning.unary_rename in v;exact v.
Definition variable G P Q n D a i A B (mp:derives G(mods P))(mq:derives G(mods Q))(typed:derives G(ty P n D(var a)B))
 (index:derives G(raw P Natural[a;i]))(declaration:derives G(raw Q Lookup[D;i;A])):derives G(Eq A B).
Proof.
 eapply(ArithmeticSourceModelWitnesses.with_model G(Add(fp P)(fp Q)));intros J f R T U H m _ _ _ _ big.
 pose proof(m _ mp)as mm;rewrite ArithmeticTypedSourceTransfer.models_rename in mm. pose proof(m _ mq)as nn;rewrite ArithmeticTypedSourceTransfer.models_rename in nn.
 pose(ip:=ArithmeticRankStampVariableGrade.include_models _ _ _ _ _ _ _ mm big(ArithmeticAdditionCancellation.extend_right J _ _)).
 pose(iq:=ArithmeticRankStampVariableGrade.include_models _ _ _ _ _ _ _ nn big(ArithmeticDigitBounds.extend_left J _ _)).
 pose proof(m _ typed)as ty0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in ty0.
 pose proof(m _ index)as nz;rewrite fact_rename in nz. pose proof(m _ declaration)as lk;rewrite fact_rename in lk.
 eapply ArithmeticTypingLeafValues.variable_value;[exact(original_model _ _ big)|exact(normal_model _ _ big)|
 exact(ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ ip nz)|exact(ArithmeticTypedSourceTransfer.numeric _ _ _ Lookup _ iq lk)|exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ ip ty0)].
Qed.
Definition at_amount G F Y n D E i c T U V (mf:derives G(cond F))(my:derives G(mods Y))(context:derives G(ins F n D Zero E))
 (decl:derives G(raw(src F)Lookup[D;i;T]))(formed:derives G(ty(src F)n D T U))(shape:derives G(ty Y(Add n(O.amount F))E(var c)V))
 (num:derives G(raw Y Natural[c;Add i(O.amount F)])):derives G(off F Zero(O.amount F)T V).
Proof.
 pose(wit:=ArithmeticTypingOffsetCarrier.subject_offset G F n D T U Zero mf(zero _ _)formed).
 eapply(ArithmeticRankStampOffsetGrade.expose _ _ _ _ _ _ wit);intros J f m t op. rewrite ArithmeticTypingOffsetOrigin.offset_rename.
 pose(P:=O.rename_parameters f F). pose(Q:=rename_parameters f Y). pose proof(m _ mf)as mp;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mp.
 pose proof(m _ context)as cx;rewrite ArithmeticOffsetContextData.insertion_rename in cx. pose proof(m _ decl)as dc;rewrite fact_rename in dc.
 assert(ix:derives J(ArithmeticIndexOffset.offset Zero(O.amount P)(rn f i)(Add(rn f i)(O.amount P))))by(apply or_right,and_intro;[apply zero|apply eq_reflexivity]).
 pose(lk:=ArithmeticTypingOffsetTransport.lookup_transport J P(rn f n)(rn f D)Zero(rn f E)(rn f i)(rn f T)t _ mp cx dc op ix).
 assert(models:derives J(mods(dst P)))by(apply and_intro;[exact(ArithmeticTypingOffsetModels.target_original _ _ mp)|exact(ArithmeticTypingOffsetSetup.target_auxiliary _ _ mp)]).
 pose(agree:=variable J Q(dst P)(Add(rn f n)(O.amount P))(rn f E)(rn f c)(Add(rn f i)(O.amount P))t(rn f V)
  ltac:(take m my ArithmeticTypedSourceTransfer.models_rename)models ltac:(take m shape ArithmeticTypedEnvironmentSyntax.typing_rename)ltac:(take m num fact_rename)lk).
 eapply ArithmeticFactTransport.transport;[|exact op];eqs.
Qed.
Theorem lookup_at G F Y n D d E i c T U V (mf:derives G(cond F))(my:derives G(mods Y))(room:derives G(Le d(O.amount F)))(cap:derives G(Le E(seed F)))
 (path:derives G(ArithmeticTypedOffsetPrefix.state F n D d E))(decl:derives G(raw(src F)Lookup[D;i;T]))(formed:derives G(ty(src F)n D T U))
 (shape:derives G(ty Y(Add n d)E(var c)V))(num:derives G(raw Y Natural[c;Add i d])):derives G(off F Zero d T V).
Proof.
 eapply ex_elim;[exact(ArithmeticTypingOffsetReamount.construct G F d mf room)|].
 match goal with |-derives (?A::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(mm:=and_right _ _ _ (here K A))end.
 pose(P:=ArithmeticTypingOffsetReamount.at_amount(O.rename_parameters S F)(rn S d)(Var 0)).
 pose proof(m _ path)as pr;rewrite ArithmeticTypedOffsetPrefix.state_rename in pr.
 pose proof(m _ formed)as ty0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in ty0.
 pose(ctx:=ArithmeticTypingOffsetCarrier.typed_context _ P(rn S n)(rn S D)(rn S T)(rn S U)mm ty0).
 pose(actual:=ArithmeticTypedOffsetPrefix.realize _ P(rn S n)(rn S D)(rn S E)mm ctx pr(m _ cap)).
 unfold shift_formula;rewrite ArithmeticTypingOffsetOrigin.offset_rename.
 exact(at_amount _ P(rename_parameters S Y)(rn S n)(rn S D)(rn S E)(rn S i)(rn S c)(rn S T)(rn S U)(rn S V)
  mm ltac:(take m my ArithmeticTypedSourceTransfer.models_rename)actual ltac:(take m decl fact_rename)ty0
  ltac:(take m shape ArithmeticTypedEnvironmentSyntax.typing_rename)ltac:(take m num fact_rename)).
Qed.
End ArithmeticFusedPathDeclarationLookupOffset.
Print Assumptions ArithmeticFusedPathDeclarationLookupOffset.lookup_at.
