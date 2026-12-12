# 整数哥德巴赫研究

研究 ℤ 上的二元哥德巴赫猜想、评估新路线或接续时，使用项目技能 [integer-goldbach-parity](.agents/skills/integer-goldbach-parity/SKILL.md)。先从精确命题和允许的输入推导，再查记录与障碍，分别检索 arXiv 和 Hexagon Math，核对前人成果和后续修订。

- 每轮研究对照[哥德巴赫研究台原始命题和依赖](references/desk.md)，优先使用官方 AI4S MCP 只读查题，状态以主站为准。
- 使用[已形式化的 RH 与 Dirichlet GRH](references/2026-dirichlet-grh.md)时核对函数族和定理签名，单列额外假设。
- 研究记录以 [ledger/records.jsonl](ledger/records.jsonl) 为准。修改后在仓库根运行 `python research.py check`，索引可用 `python research.py index --rebuild` 重建。
- 只报告实际完成的核验。区分整数与函数域、单个目标与平均、无条件与条件结论、有限模型与渐近证明。
- 仓库只收可公开的数学内容、可复现代码和必要数据。使用相对路径。实验缓存和个人工作材料留在版本控制之外。
- 对外发布、认领课题、上传材料或远程写入需单独授权。普通维护和离线复核按当前任务范围操作。
