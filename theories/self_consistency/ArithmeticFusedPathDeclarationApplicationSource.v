(** Invert a normal application at its original source-clock occurrence.
    The five typing premises have the same strict predecessor clock. The
    two readback premises and dependent substitution keep the actual codes
    chosen by that rule instance. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticDevelopedNormalDigit ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticFusedSymbolicRecursiveTyping ArithmeticSourceBetaApplicationParts ArithmeticNormalReadIdentity
 ArithmeticFusedSymbolicProductSource ArithmeticGuardedPlateauDescent ArithmeticTypingRowDescent ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticRelativeHornActions ArithmeticRelativeArgumentPruning ArithmeticTypingInversion ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticSourceModelWitnesses
 ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport.
Module ArithmeticFusedPathDeclarationApplicationSource.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation srt:=(unary TSort).
Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation src:=ArithmeticFusedSymbolicRecursiveTyping.source. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation pool:=ArithmeticTypingRowDescent.pool_limit. Local Abbreviation st:=ArithmeticTypingRowDescent.state. Local Abbreviation key:=ArithmeticGuardedPlateauDescent.key.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation line Q L op xs:=(fact L(low Q)(slot op)xs). Local Abbreviation raw Q op xs:=(fact(syntax_table Q)(Succ(syntax_bound Q))op xs).
Local Abbreviation arg:=ArithmeticRelativeHornArguments.argument. Local Abbreviation recp:=ArithmeticRelativeHornArguments.recursive_premise.
Local Abbreviation extp:=ArithmeticRelativeHornArguments.external_premise.
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition occurrence Q j n D t T:=And(ty Q n D t T)(ArithmeticTypingRowDescent.result false Q j(key n D t T)).
Lemma occurrence_ren Q j n D t T f:rename_formula f(occurrence Q j n D t T)=
 occurrence(rename_parameters f Q)(rn f j)(rn f n)(rn f D)(rn f t)(rn f T).
Proof. unfold occurrence;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticTypingRowDescent.result_ren,ArithmeticGuardedPlateauDescent.key_ren;reflexivity. Qed.
Definition fields Q j n D f u T A B c cv d dv x h p:=And (src Q j n D f(pi A B))(And (src Q j n D u A)
 (And (occurrence Q j n D A(srt c))(And (occurrence Q j(Succ n)(ext D A)B(srt d))(And (src Q j n D T(srt d))
 (And (read Q n u p u)(And(raw Q Substitute[Zero;u;B;x])(And(read Q n x h T)(And(num Q c cv)(num Q d dv))))))))).
Lemma fields_ren Q j n D f u T A B c cv d dv x h p g:rename_formula g(fields Q j n D f u T A B c cv d dv x h p)=
 fields(rename_parameters g Q)(rn g j)(rn g n)(rn g D)(rn g f)(rn g u)(rn g T)(rn g A)(rn g B)(rn g c)(rn g cv)(rn g d)(rn g dv)(rn g x)(rn g h)(rn g p).
Proof. unfold fields,num;cbn [rename_formula];rewrite !ArithmeticFusedSymbolicRecursiveTyping.source_ren,!occurrence_ren,!ArithmeticArgumentPruning.unary_rename,
 !ArithmeticBinaryConstructors.binary_rename,!ArithmeticTypedSourcePackets.read_rename,!fact_rename;reflexivity. Qed.
(** Only the application's input normality may live in a separate checker.
    Every typing and predecessor row, including both hidden formations,
    stays in its original checker. *)
Definition observed Q N j n C t T:=And(And(ty Q n C t T)(nf N n t))(ArithmeticTypingRowDescent.result false Q j(key n C t T)).
Lemma observed_ren Q N j n C t T g:rename_formula g(observed Q N j n C t T)=observed(rename_parameters g Q)(rename_parameters g N)(rn g j)(rn g n)(rn g C)(rn g t)(rn g T).
Proof. unfold observed;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticTypingRowDescent.result_ren,ArithmeticGuardedPlateauDescent.key_ren;reflexivity. Qed.
Definition mixture Q N j n D f u T A B c cv d dv x h p:=And(observed Q N j n D f(pi A B))(And(observed Q N j n D u A)
 (And(occurrence Q j n D A(srt c))(And(occurrence Q j(Succ n)(ext D A)B(srt d))(And(src Q j n D T(srt d))
 (And(read Q n u p u)(And(raw Q Substitute[Zero;u;B;x])(And(read Q n x h T)(And(num Q c cv)(num Q d dv))))))))).
Lemma mixture_ren Q N j n D f u T A B c cv d dv x h p g:rename_formula g(mixture Q N j n D f u T A B c cv d dv x h p)=
 mixture(rename_parameters g Q)(rename_parameters g N)(rn g j)(rn g n)(rn g D)(rn g f)(rn g u)(rn g T)(rn g A)(rn g B)(rn g c)(rn g cv)(rn g d)(rn g dv)(rn g x)(rn g h)(rn g p).
Proof. unfold mixture,num;cbn [rename_formula];rewrite !observed_ren,ArithmeticFusedSymbolicRecursiveTyping.source_ren,!occurrence_ren,!ArithmeticArgumentPruning.unary_rename,
 !ArithmeticBinaryConstructors.binary_rename,!ArithmeticTypedSourcePackets.read_rename,!fact_rename;reflexivity. Qed.
Definition together G Q N j n C t T (old:derives G(occurrence Q j n C t T))(norm:derives G(nf N n t)):derives G(observed Q N j n C t T).
Proof. apply and_intro;[apply and_intro;[exact(and_left _ _ _ old)|exact norm]|exact(and_right _ _ _ old)]. Qed.
Definition mark G Q j table L n D t T (mq:derives G(conditions Q))(state:derives G(st Q j table L))(ht:derives G(Le table(pool Q)))(hl:derives G(Le L(pool Q)))
 (one:derives G(line Q L Typing[n;D;t;T])):derives G(occurrence Q j n D t T).
Proof. apply and_intro;[exact (ArithmeticFusedSymbolicRecursiveTyping.original _ _ _ _ _ _ _ mq state one)|].
 eapply ArithmeticTypingRowDescent.introduce_point;[exact ht|exact hl|apply and_intro;[exact state|exact (and_right _ _ _ one)]]. Qed.
Definition rule Q L n D f u T:=ArithmeticRelativeHornActions.program_at [typing_application](normal_bound Q)(syntax_table Q)(Succ(syntax_bound Q))L(low Q)(key n D(app f u)T).
Definition selected_mixed G Q N j n D f u T table L X (mq:derives G(conditions Q))(mn:derives G(conditions N))(norm:derives G(nf N n(app f u)))
 (ht:derives G(Le table(pool Q)))(hl:derives G(Le L(pool Q)))(clock:derives G(st Q j table L))(chosen:derives G(rule Q L n D f u T))
 (use:forall J g A B c cv d dv x h p,mv G J g->derives J(mixture(rename_parameters g Q)(rename_parameters g N)(rn g j)(rn g n)(rn g D)(rn g f)(rn g u)(rn g T)A B c cv d dv x h p)->
 derives J(rename_formula g X)):derives G X.
Proof.
 pose(kids:=ArithmeticSourceBetaApplicationParts.children G N n(app f u)f u mn norm(eq_reflexivity _ _)).
 eapply ArithmeticRelativeHornCases.run;[|exact chosen];split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,ArithmeticQuantifierBlocks.raise.
 pose(g:=fun i=>15+i). pose(P:=rename_parameters g Q). pose(head:=key n D(app f u)T).
 match goal with |-derives (?H::?C) _=>pose(J:=H::C);pose(go:=ArithmeticSourceModelWitnesses.under_block 15 G(normal_bound Q)H);pose(inst0:=here C H);
 let hd:=constr:([Var 0;Var 1;app(Var 2)(Var 3);Var 6]) in let xs:=constr:([n;D;app f u;T]) in
 pose proof(arg J typing_application _ _ L(low Q)(slot Typing)hd xs 0 eq_refl inst0)as en;
 pose proof(arg J typing_application _ _ L(low Q)(slot Typing)hd xs 1 eq_refl inst0)as ec;
 pose proof(arg J typing_application _ _ L(low Q)(slot Typing)hd xs 2 eq_refl inst0)as ea;
 pose proof(arg J typing_application _ _ L(low Q)(slot Typing)hd xs 3 eq_refl inst0)as et end.
 cbn [nth] in en,ec,ea,et;unfold ArithmeticClauseFormula.up in ea;rewrite ArithmeticBinaryConstructors.binary_rename in ea.
 pose(ef:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ ea). pose(eu:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ ea).
 pose(rec:=recp J typing_application(syntax_table Q)(Succ(syntax_bound Q))L(low Q)head).
 pose(extra:=extp J typing_application(syntax_table Q)(Succ(syntax_bound Q))L(low Q)head).
 pose(tf:=rec 0(slot Typing)[Var 0;Var 1;Var 2;pi(Var 4)(Var 5)]ltac:(cbn;lia)eq_refl inst0).
 pose(tu:=rec 1(slot Typing)[Var 0;Var 1;Var 3;Var 4]ltac:(cbn;lia)eq_refl inst0).
 pose(ta:=rec 3(slot Typing)[Var 0;Var 1;Var 4;srt(Var 9)]ltac:(cbn;lia)eq_refl inst0).
 pose(tb:=rec 4(slot Typing)[Succ(Var 0);ext(Var 1)(Var 4);Var 5;srt(Var 11)]ltac:(cbn;lia)eq_refl inst0).
 pose(tc:=rec 5(slot Typing)[Var 0;Var 1;Var 6;srt(Var 11)]ltac:(cbn;lia)eq_refl inst0).
 pose(nc:=rec 6(slot Normal)[Var 0;Var 6]ltac:(cbn;lia)eq_refl inst0).
 pose(ru:=rec 7(slot ReadN)[Var 0;Var 3;Var 7;Var 8]ltac:(cbn;lia)eq_refl inst0).
 pose(rc:=rec 8(slot ReadN)[Var 0;Var 14;Var 13;Var 6]ltac:(cbn;lia)eq_refl inst0).
 pose(su:=extra 2 Substitute[Zero;Var 8;Var 5;Var 14]ltac:(cbn;lia)eq_refl inst0).
 pose proof(go _ mq)as mm;rewrite conditions_rename in mm.
 pose proof(go _ clock)as ck;rewrite ArithmeticTypingRowDescent.state_ren in ck.
 pose proof(go _ (and_left _ _ _ kids))as fn;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in fn.
 pose proof(go _ (and_right _ _ _ kids))as un;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in un.
 pose(ambient:=ArithmeticFusedSymbolicRecursiveTyping.original J P(rn g j)(rn g table)(rn g L)).
 pose(earlier:=ArithmeticFusedSymbolicProductSource.earlier J P(rn g j)(rn g table)(rn g L)).
 pose(oc:=mark J P(rn g j)(rn g table)(rn g L)). pose(ht0:=go _ ht). pose(hl0:=go _ hl).
 assert (read0:derives J(read P(rn g n)(rn g u)(Var 7)(Var 8))) by (eapply ArithmeticFactTransport.transport;[|exact (ambient ReadN _ mm ck ru)];eqs).
 pose proof(go _ mn)as modelN;rewrite conditions_rename in modelN.
 pose(e8:=symmetry _ _ _ (ArithmeticDevelopedNormalDigit.identity J(rename_parameters g N)P(rn g n)(rn g u)(Var 7)(Var 8)modelN mm un read0)).
 assert(sn:derives J(Eq(Succ(Var 0))(Succ(rn g n)))) by (apply successor;exact en).
 assert(cd:derives J(Eq(ext(Var 1)(Var 4))(ext(rn g D)(Var 4)))) by (apply ArithmeticBinaryConstructors.binary_equal;[exact ec|apply eq_reflexivity]).
 eapply (use J g (Var 4)(Var 5)(Var 9)(Var 10)(Var 11)(Var 12)(Var 14)(Var 13)(Var 7)go).
 unfold mixture;do 9 (apply and_intro;[shelve|]);shelve. Unshelve.
 - eapply together;[eapply oc;[exact mm|exact ck|exact ht0|exact hl0|eapply ArithmeticFactTransport.transport;[|exact tf];eqs]|exact fn].
 - eapply together;[eapply oc;[exact mm|exact ck|exact ht0|exact hl0|eapply ArithmeticFactTransport.transport;[|exact tu];eqs]|exact un].
 - eapply oc;[exact mm|exact ck|exact ht0|exact hl0|eapply ArithmeticFactTransport.transport;[|exact ta];eqs].
 - eapply oc;[exact mm|exact ck|exact ht0|exact hl0|eapply ArithmeticFactTransport.transport;[|exact tb];eqs].
 - eapply earlier;[exact mm|exact ck|exact ht0|exact hl0|eapply ArithmeticFactTransport.transport;[|exact tc];eqs|eapply ArithmeticFactTransport.transport;[|exact (ambient Normal _ mm ck nc)];eqs].
 - eapply ArithmeticFactTransport.transport;[|exact read0];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact su];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact (ambient ReadN _ mm ck rc)];eqs.
 - exact (extra 0 Natural[Var 9;Var 10]ltac:(cbn;lia)eq_refl inst0).
 - exact (extra 1 Natural[Var 11;Var 12]ltac:(cbn;lia)eq_refl inst0).
Qed.
Theorem descend_mixed G Q N j n D t T f u X (mq:derives G(conditions Q))(fit:derives G(Le(Succ j)(low Q)))
 (mn:derives G(conditions N))(norm0:derives G(nf N n t))(old:derives G(occurrence Q(Succ j)n D t T))(shape:derives G(Eq t(app f u)))
 (use:forall J g A B c cv d dv x h p,mv G J g->derives J(mixture(rename_parameters g Q)(rename_parameters g N)(rn g j)(rn g n)(rn g D)(rn g f)(rn g u)(rn g T)A B c cv d dv x h p)->
 derives J(rename_formula g X)):derives G X.
Proof.
 assert(eq:derives G(Eq(key n D t T)(key n D(app f u)T))) by (eapply ArithmeticFactTransport.call_equal;eqs).
 pose(typ:=and_left _ _ _ old).
 assert(bound:derives G(Le(Succ(key n D(app f u)T))(low Q))) by (eapply left_equality;[apply successor;exact eq|exact(and_left _ _ _ typ)]).
 pose(before:=ArithmeticTypingRowDescent.expose_row G Q j _ fit bound (ArithmeticGuardedPlateauDescent.recurred G Q(Succ j)_ _ eq(and_right _ _ _ old))).
 assert(norm:derives G(nf N n(app f u))) by (eapply ArithmeticFactTransport.transport;[|exact norm0];eqs).
 eapply ArithmeticTypingRowDescent.use_point;[exact before|];intros J g go table L ht hl clock.
 pose proof(go _ mq)as mm;rewrite conditions_rename in mm.
 pose proof(go _ norm)as nn;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in nn.
 pose(P:=rename_parameters g Q).
 assert (actual:derives J(rule P L(rn g n)(rn g D)(rn g f)(rn g u)(rn g T))).
 { unfold rule;eapply ArithmeticRelativeArgumentPruning.prune;[exact (ArithmeticTypingInversion.typing_plan TApp)|reflexivity|].
   eapply ArithmeticRelativeHornCases.prune;[apply ArithmeticNormalizedFacts.selection|].
   rewrite ArithmeticGuardedPlateauDescent.key_ren,ArithmeticBinaryConstructors.binary_rename in clock;exact (and_right _ _ _ clock). }
 pose proof(go _ mn)as mn0;rewrite conditions_rename in mn0.
 eapply (selected_mixed J P(rename_parameters g N)(rn g j)(rn g n)(rn g D)(rn g f)(rn g u)(rn g T)table L _ mm mn0 nn ht hl (and_left _ _ _ clock)actual).
 intros K l A B c cv d dv x h p move data;rewrite ArithmeticDomainSyntax.rename_formula_comp;
 unfold P in data;rewrite !ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp in data.
 exact (use K (fun i=>l(g i))A B c cv d dv x h p (ArithmeticSourceStageSelection.compose _ _ _ _ _ go move)data).
Qed.
Definition select G Q j n D f u T table L X (mq:derives G(conditions Q))(norm:derives G(nf Q n(app f u)))
 (ht:derives G(Le table(pool Q)))(hl:derives G(Le L(pool Q)))(clock:derives G(st Q j table L))(chosen:derives G(rule Q L n D f u T))
 (use:forall J g A B c cv d dv x h p,mv G J g->derives J(fields(rename_parameters g Q)(rn g j)(rn g n)(rn g D)(rn g f)(rn g u)(rn g T)A B c cv d dv x h p)->
 derives J(rename_formula g X)):derives G X.
Proof. exact(selected_mixed G Q Q j n D f u T table L X mq mq norm ht hl clock chosen use). Qed.
Theorem descend G Q j n D t T f u X (mq:derives G(conditions Q))(fit:derives G(Le(Succ j)(low Q)))
 (old:derives G(src Q(Succ j)n D t T))(shape:derives G(Eq t(app f u)))
 (use:forall J g A B c cv d dv x h p,mv G J g->derives J(fields(rename_parameters g Q)(rn g j)(rn g n)(rn g D)(rn g f)(rn g u)(rn g T)A B c cv d dv x h p)->
 derives J(rename_formula g X)):derives G X.
Proof.
 eapply(descend_mixed G Q Q j n D t T f u X mq fit mq (and_right _ _ _ (and_left _ _ _ old)));[apply and_intro;[exact(and_left _ _ _ (and_left _ _ _ old))|exact(and_right _ _ _ old)]|exact shape|exact use].
Qed.
End ArithmeticFusedPathDeclarationApplicationSource.
Print Assumptions ArithmeticFusedPathDeclarationApplicationSource.descend_mixed.
Print Assumptions ArithmeticFusedPathDeclarationApplicationSource.descend.
