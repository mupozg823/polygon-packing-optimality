# Paper

*Exact smallest containers for two to six congruent pieces*, by 박재석. Draft of 26 December 2026.

- [English PDF](packing-optimality-en.pdf)
- [Korean PDF](packing-optimality-ko.pdf)

The two PDFs are the same paper in two languages.

- **Not refereed.** No person outside the project has reviewed the draft.
- **Not every problem in its tables has a Lean proof.** The evidence column of each table says what each value rests on. Eight problems of Table 3 have Lean theorems in this repository. The table gives their names.
- **The computer certificates of the paper are not in this repository.** When the paper says that its certificates and checkers are not published, it means those. The Lean certificates in `Pack2/` and `PackAudit/` are separate.
- **The repository has grown since the draft.** The paper refers to commit `a7313c8` of 26 December 2026. Later additions are thirteen general theorems in `Theory.lean` and the proof for five pentagons in a square. For what is public now, read the [main README](../README.md).

Licence: the [Apache 2.0 licence](../LICENSE) of this repository is for the code. It does not cover the two PDFs in this folder.

## 한국어

「합동인 조각 둘에서 여섯을 담는 가장 작은 그릇의 정확한 크기」, 박재석. 2026년 12월 26일 초안.

- [한국어 PDF](packing-optimality-ko.pdf)
- [영어 PDF](packing-optimality-en.pdf)

두 PDF는 같은 논문의 두 언어판이다.

- **외부 심사를 받지 않았다.**
- **표에는 Lean 증명이 없는 문제도 있다.** 문제마다 무엇이 근거인지는 표의 근거 칸에 있다. 표 3의 여덟 문제는 이 저장소에 Lean 정리가 있고, 이름은 그 표에 있다.
- **논문의 컴퓨터 증서는 이 저장소에 없다.** 논문에서 공개하지 않았다고 한 증서와 검산기가 그것이다. `Pack2/`와 `PackAudit/`의 Lean 인증서는 따로 만든 것이다.
- **초안 뒤에 저장소에 더해진 것이 있다.** 논문은 2026년 12월 26일의 커밋 `a7313c8`을 가리킨다. 그 뒤 `Theory.lean`의 일반 정리 열세 개와 정사각형 속 정오각형 다섯 개의 증명이 더해졌다. 지금 무엇이 공개되어 있는지는 [저장소 README](../README.ko.md)가 최신이다.

라이선스: 이 저장소의 [Apache 2.0](../LICENSE)은 코드에만 해당한다. 이 폴더의 두 PDF는 제외한다.
