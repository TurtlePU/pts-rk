(** The original application typing fixes the intermediate substitution and
    its read. Recover its transformed result row from the physical return
    of the normalized argument substituted in the normalized codomain. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum ArithmeticCapturedBinderRows
 ArithmeticTypedModelSyntax ArithmeticFusedZeroSelection ArithmeticModelCarrier ArithmeticProjectedRawInput ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedPathDeclarationNeutralSquare
 ArithmeticDevelopedApplicationResult ArithmeticDevelopedApplicationInputs ArithmeticFusedPathDeclarationApplicationSource ArithmeticNeutralScopeInputs ArithmeticScopeCarrier.
Module ArithmeticDevelopedApplicationHead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation smove:=ArithmeticProjectedRawInput.scoped_up.
Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness. Local Abbreviation wm:=ArithmeticFusedPathDeclarationNeutralSquare.wmove.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation fr:=ArithmeticParallelPassObservation.frame. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation fields:=ArithmeticFusedPathDeclarationApplicationSource.fields.
Local Abbreviation line:=ArithmeticFusedPathDeclarationNeutralSquare.line.
Local Ltac lift m H law:=let v:=fresh in pose proof(m _ H)as v;rewrite law in v;exact v.
Local Ltac get h:=first[exact h|exact(and_left _ _ _ h)|let v:=constr:(and_right _ _ _ h)in get v].
Definition result G n k u T value X:=forall J f K x d,mv G J f->derives J(conditions K)->derives J(row K(rn f n)(rn f k)(rn f u)(rn f T)x d(rn f value))->derives J(rename_formula f X).
Definition merge G P n k u T x d value F (mp:derives G(conditions P))(op:wit G Substitute[k;u;T;x])(rd:derives G(read P n x d value))(go:result G n k u T value F):derives G F.
Proof.
 destruct op as [W [R [mr raw]]];pose(B:=sum[syntax_bound P;normal_bound P;W]).
 eapply(ArithmeticSourceModelWitnesses.with_model G B);intros J f S N H A m _ _ _ _ mk.
 pose(K:=ArithmeticTypedModelSyntax.instance(rn f B)S N H A).
 assert(sy:derives J(Le(rn f B)(syntax_bound K)))by apply ArithmeticTypedModelSyntax.syntax_cover.
 assert(aux:derives J(Le(rn f B)(normal_bound K)))by apply ArithmeticTypedModelSyntax.normal_cover.
 assert(i:derives J(inc(rename_parameters f P)K)).
 {apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;lift m mp conditions_rename|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mk|apply and_intro]];
 eapply transitive;[apply(m(Le(syntax_bound P)B))|exact sy|apply(m(Le(normal_bound P)B))|exact aux];unfold B;ArithmeticFusedZeroSelection.pick. }
 eapply(go J f K(rn f x)(rn f d)m mk);apply and_intro.
 - eapply(ArithmeticModelCarrier.original_fact J(rn f W)(syntax_bound K)(rn f R)(syntax_table K) Substitute);[eapply transitive;[apply(m(Le W B));unfold B;ArithmeticFusedZeroSelection.pick|exact sy]|lift m mr model_rename|exact(original_model _ _ mk)|lift m raw fact_rename].
 - eapply ArithmeticTypedSourceTransfer.auxiliary;[exact i|lift m rd ArithmeticTypedSourcePackets.read_rename].
Qed.
Definition assembled G Q PA PB Z q n k u a B x h T ur ar br ha hb na nb value rounds L F
 (mq:derives G(conditions Q))(ma:derives G(conditions PA))(mb:derives G(conditions PB))(mz:derives G(conditions Z))(fq:derives G(fr q))
 (cut:derives G(Le k n))(su:sc G n u)(sa:sc G(Succ n)a)(sb:sc G(Succ(Succ n))B)
 (old:wit G Substitute[Zero;a;B;x])(source:derives G(read Q(Succ n)x h T))(shift:wit G Shift[Zero;u;ur])
 (arg:derives G(row PA n k u a ar ha na))(cod:derives G(row PB(Succ n)(Succ k)ur B br hb nb))
 (norm:derives G(nf Z n value))(walk:derives G(next q n nb na L rounds value))(go:result G n k u T value F):derives G F.
Proof.
 eapply(ArithmeticDevelopedApplicationInputs.both G Q n k u x h T F mq cut su source);intros J f s t m first second st.
 pose(ra:=line _ _ _ _ ma(and_left _ _ _ arg)). pose(rb:=line _ _ _ _ mb(and_left _ _ _ cod)).
 eapply(ArithmeticFusedPathDeclarationSquareRows.collect J(rn f n)(rn f k)(rn f u)(rn f a)(rn f B)(rn f x)(rn f ar)(rn f br)(rn f ur)s _
 (m _ cut)(smove _ _ _ _ _ m sb)(smove _ _ _ _ _ m sa)(smove _ _ _ _ _ m su)(wm _ _ _ _ _ m old)first(wm _ _ _ _ _ m shift)(wm _ _ _ _ _ m rb)(wm _ _ _ _ _ m ra)).
 intros Y g W R more data;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in data.
 pose(mg:=join _ _ _ _ _ m more);pose(fg:=fun j=>g(f j)).
 pose(last:=wm _ _ _ _ _ more second);cbn [map] in last;repeat rewrite rename_term_comp in last.
 destruct last as [I [M [mi rt]]]. pose(st0:=smove _ _ _ _ _ more st);rewrite rename_term_comp in st0.
 eapply(ArithmeticDevelopedApplicationResult.hidden Y(rename_parameters fg Q)(rename_parameters fg PA)(rename_parameters fg PB)(rename_parameters fg Z)(ren fg q) W R I M
 (rn fg n)(rn fg k)(rn fg u)(rn fg a)(rn fg B)(rn fg x)(rn fg ar)(rn fg br)(rn fg ur)(rn g s)(rn fg na)(rn fg nb)(rn fg ha)(rn fg hb)(rn fg h)(rn fg T)(rn g t)(rn fg value)(rn fg rounds)(rn fg L)_
 ltac:(lift mg mq conditions_rename)ltac:(lift mg ma conditions_rename)ltac:(lift mg mb conditions_rename)ltac:(lift mg mz conditions_rename)ltac:(lift mg fq ArithmeticParallelPassObservation.frame_rename)
 ltac:(lift mg source ArithmeticTypedSourcePackets.read_rename)ltac:(lift mg (and_right _ _ _ arg) ArithmeticTypedSourcePackets.read_rename)ltac:(lift mg (and_right _ _ _ cod) ArithmeticTypedSourcePackets.read_rename)
 data mi rt st0 ltac:(lift mg norm ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(lift mg walk ArithmeticTypedSourceParallelContractum.next_rename)).
 intros E l P d after mp rd;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in rd.
 pose(op:=wm _ _ _ _ _ (join _ _ _ _ _ more after)second);cbn [map] in op;repeat rewrite rename_term_comp in op.
 eapply(merge E P(rn l(rn fg n))(rn l(rn fg k))(rn l(rn fg u))(rn l(rn fg T))(rn l(rn g t))d(rn l(rn fg value))_ mp).
 - repeat rewrite rename_term_comp;exact op.
 - repeat rewrite rename_term_comp;exact rd.
 - intros C j K v e end0 mk out;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in out.
   exact(go C _ K v e(join _ _ _ _ _ (join _ _ _ _ _ mg after)end0)mk out).
Qed.
Theorem at_source G Q P PA PB Z q j n D g a T A B c cv d dv x h p k u ur ar br ha hb na nb value rounds L F
 (mq:derives G(conditions Q))(mp:derives G(conditions P))(ma:derives G(conditions PA))(mb:derives G(conditions PB))(mz:derives G(conditions Z))(fq:derives G(fr q))
 (room:derives G(And(Le(syntax_bound Q)(syntax_bound P))(Le(ArithmeticScopeCarrier.scope_limit(normal_bound Q))(syntax_bound P))))
 (cut:derives G(Le k n))(su:sc G n u)(typing:derives G(fields Q j(Succ n)D g a T A B c cv d dv x h p))
 (shift:wit G Shift[Zero;u;ur])(arg:derives G(row PA n k u a ar ha na))(cod:derives G(row PB(Succ n)(Succ k)ur B br hb nb))
 (norm:derives G(nf Z n value))(walk:derives G(next q n nb na L rounds value))(go:result G n k u T value F):derives G F.
Proof.
 pose(sa:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ typing)))).
 pose(sb:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ typing))))).
 exact(assembled G Q PA PB Z q n k u a B x h T ur ar br ha hb na nb value rounds L F mq ma mb mz fq cut su
 (ArithmeticNeutralScopeInputs.typed_scope _ _ _ _ _ _ _ mq mp room sa)(ArithmeticNeutralScopeInputs.typed_scope _ _ _ _ _ _ _ mq mp room sb)
 (line G Q _ _ mq ltac:(get typing))ltac:(get typing)shift arg cod norm walk go).
Qed.
End ArithmeticDevelopedApplicationHead.
Print Assumptions ArithmeticDevelopedApplicationHead.at_source.
