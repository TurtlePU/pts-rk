(** Fixed raw and six-rule receivers shared by every recursive call. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts ArithmeticLogicalDeductions
 ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticFiniteSetActions ArithmeticTermTowerBounds
 ArithmeticRawSubstitutionModelSyntax ArithmeticShiftEnvelopes ArithmeticSubstitutionTransportCarrier ArithmeticSerializationBounds
 ArithmeticScopeCarrier ArithmeticFormulaActions.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation st:=subst_term.
Local Abbreviation rn:=rename_term.
Definition mapped (f:term->term)(e:nat->term) j:=f(e j).

Inductive request :=
 | source_six | source_raw | answer_raw | target_six | base_raw | scope_raw | shift_raw | target_raw | seed_raw
 | source_fit | original_fit | digit_fit
 | seed_price | raw_total | shift_total | base_price | seed_serial | scope_price | scope_total
 | shifts | transport | target_price | output_serial | six_price
 | max_seed | seed_answer | answer_base | base_scope | scope_shift | shift_target | target_six_width.

Definition row (e:nat->term) q := match q with
 | source_six=>TypingProgram.model(e 1)(e 4)(Succ(e 3))(e 2)
 | source_raw=>model(e 3)(e 4)(Succ(e 3))
 | answer_raw=>model(e 10)(e 11)(Succ(e 10))
 | target_six=>TypingProgram.model(e 12)(e 21)(Succ(e 20))(e 13)
 | base_raw=>model(e 14)(e 15)(Succ(e 14)) | scope_raw=>model(e 16)(e 17)(Succ(e 16))
 | shift_raw=>model(e 18)(e 19)(Succ(e 18)) | target_raw=>model(e 20)(e 21)(Succ(e 20))
 | seed_raw=>model(e 22)(e 23)(Succ(e 22))
 | source_fit=>Le(e 1)(e 6) | original_fit=>Le(e 3)(e 6) | digit_fit=>Le(e 6)(e 0)
 | seed_price=>Le(Workspace.price(e 6))(e 22)
 | raw_total=>Le(ArithmeticRawSubstitutionModelSyntax.target(e 22))(e 10)
 | shift_total=>Le(ArithmeticShiftEnvelopes.limit(e 22))(e 10)
 | base_price=>Le(Workspace.price(e 10))(e 14)
 | seed_serial=>Le(ArithmeticSerializationBounds.limit(e 22))(e 14)
 | scope_price=>Le(Workspace.price(e 14))(e 16) | scope_total=>Le(ArithmeticScopeCarrier.scope_limit(e 14))(e 16)
 | shifts=>Le(ArithmeticShiftEnvelopes.limit(e 16))(e 18)
 | transport=>Le(ArithmeticSubstitutionTransportCarrier.limit(e 18))(e 20)
 | target_price=>Le(Workspace.price(e 18))(e 20)
 | output_serial=>Le(ArithmeticSerializationBounds.limit(e 14))(e 20)
 | six_price=>Le(Workspace.price(e 20))(e 12)
 | max_seed=>Le(e 6)(e 22) | seed_answer=>Le(e 22)(e 10) | answer_base=>Le(e 10)(e 14)
 | base_scope=>Le(e 14)(e 16) | scope_shift=>Le(e 16)(e 18) | shift_target=>Le(e 18)(e 20)
 | target_six_width=>Le(e 20)(e 12)
 end.

Definition all_requests:=[source_six;source_raw;answer_raw;target_six;base_raw;scope_raw;shift_raw;target_raw;seed_raw;
 source_fit;original_fit;digit_fit;seed_price;raw_total;shift_total;base_price;seed_serial;
 scope_price;scope_total;shifts;transport;target_price;output_serial;six_price;max_seed;seed_answer;answer_base;base_scope;
 scope_shift;shift_target;target_six_width].
Definition rows e qs:=fold_right And(Eq Zero Zero)(map(row e)qs).
Definition frame e:=rows e all_requests.

Lemma row_sub e q f:subst_formula f(row e q)=row(mapped(st f)e)q.
Proof.
 destruct q;unfold row.
 1,4:unfold TypingProgram.model;rewrite ArithmeticLeastModelSubstitution.least_subst,ArithmeticHornModelSubstitution.relative_operator_subst;reflexivity.
 1-7:apply ArithmeticHornModelSubstitution.original_model_subst.
 all:cbn[subst_formula];unfold Workspace.price;
 rewrite ?ArithmeticRawSubstitutionModelSyntax.target_subst,?ArithmeticShiftEnvelopes.limit_subst,
 ?ArithmeticTermTowerBounds.iterate_subst,?ArithmeticSerializationBounds.limit_subst,
 ?ArithmeticSubstitutionTransportCarrier.limit_subst,?ArithmeticScopeCarrier.scope_limit_subst;reflexivity.
Qed.
Lemma rows_sub e qs f:subst_formula f(rows e qs)=rows(mapped(st f)e)qs.
Proof. induction qs as [|q qs ih];[reflexivity|change((And(subst_formula f(row e q))(subst_formula f(rows e qs)))=
 (And(row(mapped(st f)e)q)(rows(mapped(st f)e)qs)));rewrite row_sub,ih;reflexivity]. Qed.
Lemma frame_sub e:subst_formula e(frame Var)=frame e.
Proof. apply rows_sub. Qed.
Lemma frame_ren e f:rename_formula f(frame e)=frame(mapped(rn f)e).
Proof. rewrite <-(frame_sub e),ArithmeticFormulaActions.rename_subst_formula,frame_sub;reflexivity. Qed.
Scheme Equality for request.
Fixpoint position q qs:=match qs with
 |nil=>0|x::tail=>if request_beq q x then 0 else S(position q tail) end.
Lemma found q:nth_error all_requests(position q all_requests)=Some q.
Proof. destruct q;reflexivity. Qed.
Lemma get_rows G e qs q j (has:nth_error qs j=Some q)(fund:derives G(rows e qs)):derives G(row e q).
Proof.
 revert j has;induction qs as [|a qs ih];intros [|j] has;try discriminate.
 - inversion has;subst;exact(and_left _ _ _ fund).
 - exact(ih (and_right _ _ _ fund) j has).
Qed.
Definition get G e q (fund:derives G(frame e)):derives G(row e q):=
 get_rows G e all_requests q _ (found q) fund.
