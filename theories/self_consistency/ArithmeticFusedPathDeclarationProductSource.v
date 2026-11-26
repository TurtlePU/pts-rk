(** Separate the original typing clock from the observer that certifies a
    hidden product is normal. Both literal child typings are taken from the
    original predecessor table, even if normality was obtained elsewhere. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFusedPathDeclarationApplicationSource ArithmeticDevelopedNormalDigit ArithmeticTypingNormality ArithmeticTypedModelSyntax ArithmeticFusedSymbolicDeclarationRead ArithmeticFusedZeroSelection StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedCompactVariableOrigin ArithmeticFusedSymbolicRecursiveTyping ArithmeticTypedSourceProductTyping ArithmeticTypedSourcePackets ArithmeticNormalReadIdentity
 ArithmeticGuardedPlateauDescent ArithmeticTypingRowDescent ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornActions ArithmeticRelativeArgumentPruning
 ArithmeticTypingInversion ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport.
Module ArithmeticFusedPathDeclarationProductSource.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation srt:=(unary TSort). Local Abbreviation pi:=(binary TPi).
Local Abbreviation xt:=(binary GExtend). Local Abbreviation src:=ArithmeticFusedSymbolicRecursiveTyping.source. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation pool:=ArithmeticTypingRowDescent.pool_limit. Local Abbreviation st:=ArithmeticTypingRowDescent.state. Local Abbreviation key:=ArithmeticGuardedPlateauDescent.key.
Local Abbreviation raw Q op xs:=(fact (syntax_table Q)(Succ(syntax_bound Q)) op xs). Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation line Q L op xs:=(fact L (low Q)(slot op)xs). Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation Karg:=ArithmeticRelativeHornArguments.argument. Local Abbreviation Krec:=ArithmeticRelativeHornArguments.recursive_premise. Local Abbreviation Kext:=ArithmeticRelativeHornArguments.external_premise.
Local Abbreviation occ:=ArithmeticFusedPathDeclarationApplicationSource.occurrence.
Definition fields Q P j n D A B T a av b bv c cv:=And(Eq T(srt c))(And(num Q a av)(And(num Q b bv)(And(num Q c cv)
 (And(raw Q Maximum[Succ av;bv;cv])(And(occ Q j n D A(srt a))(And(occ Q j(Succ n)(xt D A)B(srt b))(And(nf P n A)(nf P(Succ n)B)))))))).
Lemma fields_ren Q P j n D A B T a av b bv c cv f:rename_formula f(fields Q P j n D A B T a av b bv c cv)=
 fields(rename_parameters f Q)(rename_parameters f P)(rn f j)(rn f n)(rn f D)(rn f A)(rn f B)(rn f T)(rn f a)(rn f av)(rn f b)(rn f bv)(rn f c)(rn f cv).
Proof. unfold fields,num;cbn [rename_formula];rewrite !ArithmeticFusedPathDeclarationApplicationSource.occurrence_ren,!ArithmeticHereditaryNormalSyntax.normal_rename,!fact_rename,!ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition rule Q L n D A B T:=ArithmeticRelativeHornActions.program_at [typing_product] (normal_bound Q)(syntax_table Q)(Succ(syntax_bound Q))L(low Q)(key n D (pi A B)T).
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition select G Q N j n D A B T table L X (mq:derives G (conditions Q))(mn:derives G(conditions N))(norm:derives G(nf N n(pi A B)))
 (ht:derives G (Le table(pool Q)))(hl:derives G (Le L(pool Q)))(clock:derives G (st Q j table L))(selected:derives G (rule Q L n D A B T))
 (use:forall J f a av b bv c cv,mv G J f->derives J (fields (rename_parameters f Q)(rename_parameters f N)(rn f j)(rn f n)(rn f D)(rn f A)(rn f B)(rn f T)a av b bv c cv)->
 derives J (rename_formula f X)):derives G X.
Proof.
 pose (normal:=ArithmeticTypedSourceProductTyping.normal_children _ _ _ _ _ mn norm).
 eapply ArithmeticRelativeHornCases.run;[|exact selected]. split;[|exact tt]. unfold ArithmeticRelativeHornCases.branch,ArithmeticQuantifierBlocks.raise.
 pose (f:=fun i=>12+i). pose (P:=rename_parameters f Q). pose (op:=typing_product). pose (Z:=key n D (pi A B) T).
 match goal with |- derives (?h::?c) _=>pose (J:=h::c);pose (m:=ArithmeticSourceModelWitnesses.under_block 12 G (normal_bound Q) h);pose (mx:=here c h);
 let H:=constr:([Var 0;Var 1;pi(Var 2)(Var 3);srt(Var 10)]) in let V:=constr:([n;D;pi A B;T]) in
 pose proof (Karg J op _ _ L (low Q)(slot Typing)H V 0 eq_refl mx) as en;
 pose proof (Karg J op _ _ L (low Q)(slot Typing)H V 1 eq_refl mx) as ed;
 pose proof (Karg J op _ _ L (low Q)(slot Typing)H V 2 eq_refl mx) as ep;
 pose proof (Karg J op _ _ L (low Q)(slot Typing)H V 3 eq_refl mx) as et end.
 cbn [nth] in en,ed,ep,et;unfold ArithmeticClauseFormula.up in ep;rewrite ArithmeticBinaryConstructors.binary_rename in ep.
 pose (ea:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ ep). pose (eb:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ ep).
 pose (rec:=Krec J op (syntax_table Q)(Succ(syntax_bound Q)) L (low Q) Z).
 pose (ext:=Kext J op (syntax_table Q)(Succ(syntax_bound Q)) L (low Q) Z).
 pose (ta:=rec 0 (slot Typing) [Var 0;Var 1;Var 2;srt (Var 6)] ltac:(cbn;lia) eq_refl mx).
 pose (rd:=rec 1 (slot ReadN) [Var 0;Var 2;Var 5;Var 4] ltac:(cbn;lia) eq_refl mx).
 pose (tb:=rec 2 (slot Typing) [Succ(Var 0);xt(Var 1)(Var 4);Var 3;srt(Var 8)] ltac:(cbn;lia) eq_refl mx).
 pose proof (m _ mq) as qc;rewrite conditions_rename in qc.
 pose proof (m _ clock) as actual;rewrite ArithmeticTypingRowDescent.state_ren in actual.
 pose proof (m _ (and_left _ _ _ normal)) as na;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in na.
 pose proof (m _ (and_right _ _ _ normal)) as nb;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nb.
 assert (read:derives J (line P (rn f L) ReadN [rn f n;rn f A;Var 5;Var 4])) by (eapply ArithmeticFactTransport.transport;[|exact rd];eqs).
 pose (image:=ArithmeticFusedSymbolicRecursiveTyping.original _ _ _ _ _ _ _ qc actual read).
 pose proof(m _ mn)as pn;rewrite conditions_rename in pn.
 pose(norm_id:=ArithmeticDevelopedNormalDigit.identity J(rename_parameters f N)P(rn f n)(rn f A)(Var 5)(Var 4)pn qc na image).
 assert (ex:derives J (Eq (xt(Var 1)(Var 4))(xt(rn f D)(rn f A)))) by (apply ArithmeticBinaryConstructors.binary_equal;[exact ed|apply symmetry;exact norm_id]).
 assert (ec:derives J (Eq (Succ(Var 0))(Succ(rn f n)))) by (apply successor;exact en).
 assert (da:derives J (line P (rn f L) Typing [rn f n;rn f D;rn f A;srt(Var 6)])) by (eapply ArithmeticFactTransport.transport;[|exact ta];eqs).
 assert (db:derives J (line P (rn f L) Typing [Succ(rn f n);xt(rn f D)(rn f A);rn f B;srt(Var 8)])) by (eapply ArithmeticFactTransport.transport;[|exact tb];eqs).
 eapply (use J f (Var 6)(Var 7)(Var 8)(Var 9)(Var 10)(Var 11)m);unfold fields.
 apply and_intro;[apply symmetry;exact et|].
 apply and_intro;[exact (ext 0 Natural [Var 6;Var 7] ltac:(cbn;lia) eq_refl mx)|].
 apply and_intro;[exact (ext 1 Natural [Var 8;Var 9] ltac:(cbn;lia) eq_refl mx)|].
 apply and_intro;[exact (ext 2 Natural [Var 10;Var 11] ltac:(cbn;lia) eq_refl mx)|].
 apply and_intro;[exact (ext 3 Maximum [Succ(Var 7);Var 9;Var 11] ltac:(cbn;lia) eq_refl mx)|].
 apply and_intro.
 - exact (ArithmeticFusedPathDeclarationApplicationSource.mark J P _ _ _ _ _ _ _ qc actual (m _ ht)(m _ hl)da).
 - apply and_intro;[exact(ArithmeticFusedPathDeclarationApplicationSource.mark J P _ _ _ _ _ _ _ qc actual (m _ ht)(m _ hl)db)|apply and_intro;assumption].
Qed.
Definition descend G Q N j n D t T A B X (mq:derives G (conditions Q))(fit:derives G (Le (Succ j)(low Q)))
 (mn:derives G(conditions N))(normal:derives G(nf N n t))(old:derives G(occ Q(Succ j)n D t T))(shape:derives G (Eq t(pi A B)))
 (use:forall J f a av b bv c cv,mv G J f->derives J (fields (rename_parameters f Q)(rename_parameters f N)(rn f j)(rn f n)(rn f D)(rn f A)(rn f B)(rn f T)a av b bv c cv)->
 derives J (rename_formula f X)):derives G X.
Proof.
 assert (eq:derives G (Eq (key n D t T)(key n D (pi A B)T))) by (eapply ArithmeticFactTransport.call_equal;eqs).
 pose (typed:=and_left _ _ _ old).
 assert (bound:derives G (Le (Succ(key n D (pi A B)T))(low Q))) by (eapply left_equality;[apply successor;exact eq|exact (and_left _ _ _ typed)]).
 pose (before:=ArithmeticTypingRowDescent.expose_row G Q j _ fit bound (ArithmeticGuardedPlateauDescent.recurred G Q (Succ j) _ _ eq (and_right _ _ _ old))).
 assert(norm:derives G(nf N n(pi A B)))by(eapply ArithmeticFactTransport.transport;[|exact normal];eqs).
 eapply ArithmeticTypingRowDescent.use_point;[exact before|];intros J f m table L ht hl clock.
 pose proof (m _ mq) as qc;rewrite conditions_rename in qc. pose proof (m _ norm) as no;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in no.
 pose (P:=rename_parameters f Q).
 assert (actual:derives J (rule P L (rn f n)(rn f D)(rn f A)(rn f B)(rn f T))).
 { unfold rule;eapply ArithmeticRelativeArgumentPruning.prune;[exact (ArithmeticTypingInversion.typing_plan TPi)|reflexivity|].
   eapply ArithmeticRelativeHornCases.prune;[apply ArithmeticNormalizedFacts.selection|].
   rewrite ArithmeticGuardedPlateauDescent.key_ren,ArithmeticBinaryConstructors.binary_rename in clock;exact (and_right _ _ _ clock). }
 pose proof(m _ mn)as pn;rewrite conditions_rename in pn.
 eapply (select J P(rename_parameters f N)(rn f j)(rn f n)(rn f D)(rn f A)(rn f B)(rn f T)table L _ qc pn no ht hl (and_left _ _ _ clock) actual).
 intros K g a av b bv c cv push data;rewrite ArithmeticDomainSyntax.rename_formula_comp;
 unfold P in data;rewrite !ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp in data.
 exact (use K (fun i=>g(f i))a av b bv c cv (ArithmeticSourceStageSelection.compose _ _ _ _ _ m push) data).
Qed.
(** Construct the independent normality witness directly from the original
    operator typing. Its size never enters the original row clock. *)
Theorem normals G Q n D f A B X (mq:derives G(conditions Q))(typed:derives G(ArithmeticTypedEnvironmentSyntax.typing Q n D f(pi A B)))
 (use:forall J g P,mv G J g->derives J(conditions P)->derives J(nf P(rn g n)(rn g A))->derives J(nf P(Succ(rn g n))(rn g B))->derives J(rename_formula g X)):derives G X.
Proof.
 eapply(ArithmeticSourceModelWitnesses.with_model G(ArithmeticFusedSymbolicDeclarationRead.room Q));intros J g R N T E m _ _ _ _ mm.
 rewrite ArithmeticFusedSymbolicDeclarationRead.room_ren in mm. pose(P:=rename_parameters g Q). pose(Y:=ArithmeticTypedModelSyntax.instance(ArithmeticFusedSymbolicDeclarationRead.room P)R N T E).
 pose proof(m _ mq)as mr;rewrite conditions_rename in mr. pose proof(m _ typed)as tt;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in tt.
 assert(normal:derives J(nf Y(rn g n)(pi(rn g A)(rn g B)))).
 {eapply(ArithmeticTypingNormality.type_normal J(normal_bound P)(syntax_bound P)(syntax_bound Y)(normal_bound Y)(syntax_table P)(syntax_table Y)(normal_table P)(normal_table Y)(rn g n)(rn g D)(rn g f)(pi(rn g A)(rn g B)));
 [eapply transitive with(t:=ArithmeticFusedSymbolicDeclarationRead.room P);[unfold ArithmeticFusedSymbolicDeclarationRead.room;ArithmeticFusedZeroSelection.pick|apply ArithmeticTypedModelSyntax.syntax_cover]|
 eapply transitive with(t:=ArithmeticFusedSymbolicDeclarationRead.room P);[unfold ArithmeticFusedSymbolicDeclarationRead.room;ArithmeticFusedZeroSelection.pick|apply ArithmeticTypedModelSyntax.normal_cover]|
 exact(original_model _ _ mr)|exact(original_model _ _ mm)|exact(normal_model _ _ mr)|exact(normal_model _ _ mm)|exact tt]. }
 pose(two:=ArithmeticTypedSourceProductTyping.normal_children _ _ _ _ _ mm normal).
 exact(use J g Y m mm(and_left _ _ _ two)(and_right _ _ _ two)).
Qed.
End ArithmeticFusedPathDeclarationProductSource.
Print Assumptions ArithmeticFusedPathDeclarationProductSource.descend.
Print Assumptions ArithmeticFusedPathDeclarationProductSource.normals.
